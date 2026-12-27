import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.ArrFreeLower
import FormalRV.QParam.Elab

/-!
# Literal-argument substitution agrees with environment binding

Elaborating a gadget body with its parameters replaced by literal arguments is elaborating it with the
parameters bound in front of the caller's environment, when every gadget the body reaches reads only its own
parameters and loop binders, and every call binds all of its callee's parameters. This module defines the
parameter-only expressions, predicates and circuits (`eOnly`, `pOnly`, `cOnly`) and the closure condition
`Closed`, shows that elaboration reads the environment only at the names the circuit reads
(`inst_env_congr`), and proves the substitution law as `bridge`.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.EnvLower

open FormalRV.Shor.Program.GateLang
open FormalRV.Symbolic (NExpr ScalarEnv)
open ArrFreeLower (callsOf isId_subst)
open FormalRV.QParam (isGround isLitE groundAfter)

/-- the value of a name in an environment -/
abbrev get (E : VarEnv) (s : String) : Nat := ScalarEnv.get E s

theorem get_cons (E : VarEnv) (p : String × Nat) (s : String) :
    get (p :: E) s = if p.1 = s then p.2 else get E s := by
  by_cases h : p.1 = s
  · subst h; simp [get, ScalarEnv.get, FormalRV.Symbolic.instScalarEnvVarEnv]
  · have hb : (p.1 == s) = false := by simpa using! h
    simp [get, ScalarEnv.get, FormalRV.Symbolic.instScalarEnvVarEnv, hb, h]

/-- an expression reads only names of `V` -/
def eOnly (V : List String) : NExpr → Bool
  | .var s => V.contains s
  | .lit _ => true
  | .add a b => eOnly V a && eOnly V b
  | .sub a b => eOnly V a && eOnly V b
  | .mul a b => eOnly V a && eOnly V b
  | .div a b => eOnly V a && eOnly V b
  | .pow a b => eOnly V a && eOnly V b
  | .mod a b => eOnly V a && eOnly V b
  | .idx _ i => eOnly V i
  | .ifLt x y a b => eOnly V x && eOnly V y && eOnly V a && eOnly V b
  | .tableMax _ b => eOnly V b
  | .recBand lo hi st => eOnly V lo && eOnly V hi && eOnly V st

theorem eval_eOnly (V : List String) (E1 E2 : VarEnv) (a : ArrEnv)
    (hE : ∀ s ∈ V, get E1 s = get E2 s) :
    ∀ e : NExpr, eOnly V e = true → NExpr.eval E1 a e = NExpr.eval E2 a e
  | .var s, h => by
      simp only [eOnly, List.contains_iff_mem] at h
      exact hE s h
  | .lit _, _ => rfl
  | .add x y, h | .sub x y, h | .mul x y, h | .div x y, h | .pow x y, h | .mod x y, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.eval, eval_eOnly V E1 E2 a hE x h.1, eval_eOnly V E1 E2 a hE y h.2]
  | .idx n i, h => by
      simp only [eOnly] at h
      simp only [NExpr.eval, eval_eOnly V E1 E2 a hE i h]
  | .ifLt x y p q, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.eval, eval_eOnly V E1 E2 a hE x h.1.1.1, eval_eOnly V E1 E2 a hE y h.1.1.2,
        eval_eOnly V E1 E2 a hE p h.1.2, eval_eOnly V E1 E2 a hE q h.2]
  | .tableMax n b, h => by
      simp only [eOnly] at h
      simp only [NExpr.eval, eval_eOnly V E1 E2 a hE b h]
  | .recBand lo hi st, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.eval, eval_eOnly V E1 E2 a hE lo h.1.1, eval_eOnly V E1 E2 a hE hi h.1.2,
        eval_eOnly V E1 E2 a hE st h.2]

theorem eOnly_mono (V W : List String) (hVW : ∀ s ∈ V, s ∈ W) :
    ∀ e : NExpr, eOnly V e = true → eOnly W e = true
  | .var s, h => by
      simp only [eOnly, List.contains_iff_mem] at h ⊢; exact hVW s h
  | .lit _, _ => rfl
  | .add x y, h | .sub x y, h | .mul x y, h | .div x y, h | .pow x y, h | .mod x y, h => by
      simp only [eOnly, Bool.and_eq_true] at h ⊢
      exact ⟨eOnly_mono V W hVW x h.1, eOnly_mono V W hVW y h.2⟩
  | .idx n i, h => by simp only [eOnly] at h ⊢; exact eOnly_mono V W hVW i h
  | .ifLt x y p q, h => by
      simp only [eOnly, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨eOnly_mono V W hVW x h.1.1.1, eOnly_mono V W hVW y h.1.1.2⟩,
        eOnly_mono V W hVW p h.1.2⟩, eOnly_mono V W hVW q h.2⟩
  | .tableMax n b, h => by simp only [eOnly] at h ⊢; exact eOnly_mono V W hVW b h
  | .recBand lo hi st, h => by
      simp only [eOnly, Bool.and_eq_true] at h ⊢
      exact ⟨⟨eOnly_mono V W hVW lo h.1.1, eOnly_mono V W hVW hi h.1.2⟩,
        eOnly_mono V W hVW st h.2⟩

/-- closed values read every name list -/
theorem eOnly_closed (W : List String) (σ : List (String × NExpr))
    (h : ∀ p ∈ σ, eOnly [] p.2 = true) : ∀ p ∈ σ, eOnly W p.2 = true :=
  fun p hp => eOnly_mono [] W (fun s hs => absurd hs List.not_mem_nil) _ (h p hp)

/-- replacing names by expressions reading `W` leaves an expression reading `W` -/
theorem eOnly_subst (V W : List String) (σ : List (String × NExpr))
    (hσ : ∀ p ∈ σ, eOnly W p.2 = true)
    (hV : ∀ s ∈ V, s ∈ W ∨ s ∈ σ.map Prod.fst) :
    ∀ e : NExpr, eOnly V e = true → eOnly W (e.subst σ) = true
  | .var s, h => by
      simp only [eOnly, List.contains_iff_mem] at h
      simp only [NExpr.subst]
      cases hf : σ.find? (fun p => p.1 == s) with
      | some p => exact hσ p (List.mem_of_find?_eq_some hf)
      | none =>
          rcases hV s h with hw | hk
          · simp only [eOnly, List.contains_iff_mem]; exact hw
          · exfalso
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
            have := List.find?_eq_none.mp hf p hp
            simp at this
  | .lit _, _ => rfl
  | .add x y, h | .sub x y, h | .mul x y, h | .div x y, h | .pow x y, h | .mod x y, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.subst, eOnly, eOnly_subst V W σ hσ hV x h.1, eOnly_subst V W σ hσ hV y h.2,
        Bool.and_self]
  | .idx n i, h => by
      simp only [eOnly] at h
      simp only [NExpr.subst, eOnly, eOnly_subst V W σ hσ hV i h]
  | .ifLt x y p q, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.subst, eOnly, eOnly_subst V W σ hσ hV x h.1.1.1,
        eOnly_subst V W σ hσ hV y h.1.1.2, eOnly_subst V W σ hσ hV p h.1.2,
        eOnly_subst V W σ hσ hV q h.2, Bool.and_self]
  | .tableMax n b, h => by
      simp only [eOnly] at h
      simp only [NExpr.subst, eOnly, eOnly_subst V W σ hσ hV b h]
  | .recBand lo hi st, h => by
      simp only [eOnly, Bool.and_eq_true] at h
      simp only [NExpr.subst, eOnly, eOnly_subst V W σ hσ hV lo h.1.1,
        eOnly_subst V W σ hσ hV hi h.1.2, eOnly_subst V W σ hσ hV st h.2, Bool.and_self]

/-- a predicate reads only names of `V` -/
def pOnly (V : List String) : GPred → Bool
  | .testBit c n => eOnly V c && eOnly V n
  | .isZero e => eOnly V e
  | .nonzero e => eOnly V e

theorem peval_pOnly (V : List String) (E1 E2 : VarEnv) (a : ArrEnv)
    (hE : ∀ s ∈ V, get E1 s = get E2 s) (p : GPred) (h : pOnly V p = true) :
    p.eval E1 a = p.eval E2 a := by
  cases p with
  | testBit c n =>
      simp only [pOnly, Bool.and_eq_true] at h
      simp only [GPred.eval, eval_eOnly V E1 E2 a hE c h.1, eval_eOnly V E1 E2 a hE n h.2]
  | isZero e => simp only [pOnly] at h; simp only [GPred.eval, eval_eOnly V E1 E2 a hE e h]
  | nonzero e => simp only [pOnly] at h; simp only [GPred.eval, eval_eOnly V E1 E2 a hE e h]

theorem pOnly_mono (V W : List String) (hVW : ∀ s ∈ V, s ∈ W) (p : GPred)
    (h : pOnly V p = true) : pOnly W p = true := by
  cases p with
  | testBit c n =>
      simp only [pOnly, Bool.and_eq_true] at h ⊢
      exact ⟨eOnly_mono V W hVW c h.1, eOnly_mono V W hVW n h.2⟩
  | isZero e => exact eOnly_mono V W hVW e h
  | nonzero e => exact eOnly_mono V W hVW e h

theorem pOnly_subst (V W : List String) (σ : List (String × NExpr))
    (hσ : ∀ p ∈ σ, eOnly W p.2 = true) (hV : ∀ s ∈ V, s ∈ W ∨ s ∈ σ.map Prod.fst) (p : GPred)
    (h : pOnly V p = true) : pOnly W (p.subst σ) = true := by
  cases p with
  | testBit c n =>
      simp only [pOnly, Bool.and_eq_true] at h
      simp only [GPred.subst, pOnly, eOnly_subst V W σ hσ hV c h.1, eOnly_subst V W σ hσ hV n h.2,
        Bool.and_self]
  | isZero e => exact eOnly_subst V W σ hσ hV e h
  | nonzero e => exact eOnly_subst V W σ hσ hV e h

/-- a circuit reads only names of `V` (loop binders added) and places every call by the identity -/
def cOnly : List String → Circ → Bool
  | _, .skip => true
  | V, .X q => eOnly V q
  | V, .CX a b => eOnly V a && eOnly V b
  | V, .CCX a b c => eOnly V a && eOnly V b && eOnly V c
  | V, .H q => eOnly V q
  | V, .Rz q k => eOnly V q && eOnly V k
  | V, .measure q c => eOnly V q && eOnly V c
  | V, .cif c b => eOnly V c && cOnly V b
  -- a record parity: its count reads `V`; its records and selection may read the binder; its body
  -- (one parity leaf, which never reads the binder) reads `V` without it
  | V, .cifPar v n c q b => eOnly V n && eOnly (v :: V) c && pOnly (v :: V) q &&
      cOnly (V.filter (· != v)) b
  | V, .prim _ args => args.all (eOnly V)
  | V, .call _ args m => args.all (eOnly V) && m.isId
  | V, .ctrl c b => eOnly V c && cOnly V b
  | V, .embed o b => eOnly V o && cOnly V b
  | V, .ite p a b => pOnly V p && cOnly V a && cOnly V b
  | V, .seq a b => cOnly V a && cOnly V b
  | V, .forRange v lo hi b => eOnly V lo && eOnly V hi && cOnly (v :: V) b
  | V, .forRangeH v lo hi b => eOnly V lo && eOnly V hi && cOnly (v :: V) b
  | V, .forRangeDown v hi b => eOnly V hi && cOnly (v :: V) b

/-- the calls of a circuit with their argument counts, direction stripped -/
def callsA : Circ → List (String × Nat)
  | .call n args _ => [(if isRev n then dropRev n else n, args.length)]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsA b
  | .ite _ a b | .seq a b => callsA a ++ callsA b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsA b
  | _ => []

/-- every call names a gadget of `R` and binds all of its parameters -/
def CallsIn (genv : GadgetEnv) (R : List String) (c : Circ) : Prop :=
  ∀ p ∈ callsA c, p.1 ∈ R ∧ ∀ d, genv.find p.1 = some d → d.params.length ≤ p.2

instance (genv : GadgetEnv) (R : List String) (c : Circ) : Decidable (CallsIn genv R c) := by
  unfold CallsIn; infer_instance

/-- `R` is closed: every gadget of it reads only its parameters and calls within `R` -/
def Closed (genv : GadgetEnv) (R : List String) : Prop :=
  ∀ n ∈ R, ∀ d, genv.find n = some d → cOnly d.params d.body = true ∧ CallsIn genv R d.body

instance (genv : GadgetEnv) (R : List String) : Decidable (Closed genv R) := by
  unfold Closed; infer_instance

theorem cOnly_mono : ∀ (c : Circ) (V W : List String), (∀ s ∈ V, s ∈ W) →
    cOnly V c = true → cOnly W c = true := by
  intro c
  induction c with
  | cifPar v n k q b ih =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      have hvW : ∀ s ∈ v :: V, s ∈ v :: W := fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hVW s hs)
      have hfW : ∀ s ∈ V.filter (· != v), s ∈ W.filter (· != v) := fun s hs => by
        obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
        exact List.mem_filter.mpr ⟨hVW s hs1, hs2⟩
      exact ⟨⟨⟨eOnly_mono V W hVW n h.1.1.1, eOnly_mono _ _ hvW k h.1.1.2⟩,
        pOnly_mono _ _ hvW q h.1.2⟩, ih _ _ hfW h.2⟩
  | skip => intro _ _ _ _; rfl
  | X q | H q => intro V W hVW h; exact eOnly_mono V W hVW q h
  | CX a b | Rz a b | measure a b =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      exact ⟨eOnly_mono V W hVW a h.1, eOnly_mono V W hVW b h.2⟩
  | CCX a b c =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      exact ⟨⟨eOnly_mono V W hVW a h.1.1, eOnly_mono V W hVW b h.1.2⟩, eOnly_mono V W hVW c h.2⟩
  | prim n args =>
      intro V W hVW h
      simp only [cOnly, List.all_eq_true] at h ⊢
      exact fun e he => eOnly_mono V W hVW e (h e he)
  | call n args m =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true, List.all_eq_true] at h ⊢
      exact ⟨fun e he => eOnly_mono V W hVW e (h.1 e he), h.2⟩
  | cif c b ih | ctrl c b ih | embed c b ih =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      exact ⟨eOnly_mono V W hVW c h.1, ih V W hVW h.2⟩
  | ite p a b iha ihb =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      exact ⟨⟨pOnly_mono V W hVW p h.1.1, iha V W hVW h.1.2⟩, ihb V W hVW h.2⟩
  | seq a b iha ihb =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      exact ⟨iha V W hVW h.1, ihb V W hVW h.2⟩
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      refine ⟨⟨eOnly_mono V W hVW lo h.1.1, eOnly_mono V W hVW hi h.1.2⟩, ih _ _ ?_ h.2⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hVW s hs)
  | forRangeDown v hi b ih =>
      intro V W hVW h
      simp only [cOnly, Bool.and_eq_true] at h ⊢
      refine ⟨eOnly_mono V W hVW hi h.1, ih _ _ ?_ h.2⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hVW s hs)

/-- binder-extended key coverage -/
theorem cover_bind (V W : List String) (σ : List (String × NExpr)) (v : String)
    (hV : ∀ s ∈ V, s ∈ W ∨ s ∈ σ.map Prod.fst) :
    ∀ s ∈ v :: V, s ∈ v :: W ∨ s ∈ (σ.filter (fun p => p.1 != v)).map Prod.fst := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact Or.inl List.mem_cons_self
  · rcases hV s hs with hw | hk
    · exact Or.inl (List.mem_cons_of_mem _ hw)
    · by_cases hsv : s = v
      · subst hsv; exact Or.inl List.mem_cons_self
      · right
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
        exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using! hsv⟩, rfl⟩

theorem cOnly_substE : ∀ (c : Circ) (V W : List String) (σ : List (String × NExpr)),
    (∀ p ∈ σ, eOnly [] p.2 = true) → (∀ s ∈ V, s ∈ W ∨ s ∈ σ.map Prod.fst) →
    cOnly V c = true → cOnly W (c.substE σ) = true ∧ callsA (c.substE σ) = callsA c := by
  intro c
  induction c with
  | cifPar v n k q b ih =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      have hσ' : ∀ p ∈ σ.filter (fun p => p.1 != v), eOnly [] p.2 = true :=
        fun p hp => hσ0 p (List.mem_filter.mp hp).1
      have hVf : ∀ s ∈ V.filter (· != v), s ∈ W.filter (· != v) ∨
          s ∈ (σ.filter (fun p => p.1 != v)).map Prod.fst := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := List.mem_filter.mp hs
        rcases hV s hs1 with hw | hk
        · exact Or.inl (List.mem_filter.mpr ⟨hw, hs2⟩)
        · right
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
          exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, hs2⟩, rfl⟩
      obtain ⟨h1, h2⟩ := ih (V.filter (· != v)) (W.filter (· != v)) _ hσ' hVf h.2
      have hσv := eOnly_closed (v :: W) _ hσ'
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV n h.1.1.1,
          eOnly_subst (v :: V) (v :: W) _ hσv (cover_bind V W σ v hV) k h.1.1.2,
          pOnly_subst (v :: V) (v :: W) _ hσv (cover_bind V W σ v hV) q h.1.2, h1, Bool.and_self],
        by simp only [Circ.substE, callsA, h2]⟩
  | skip => intro _ _ _ _ _ _; exact ⟨rfl, rfl⟩
  | X q | H q => intro V W σ hσ0 hV h; exact ⟨eOnly_subst V W σ (eOnly_closed W σ hσ0) hV q h, rfl⟩
  | CX a b | Rz a b | measure a b =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV a h.1,
        eOnly_subst V W σ hσ hV b h.2, Bool.and_self], rfl⟩
  | CCX a b c =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV a h.1.1,
        eOnly_subst V W σ hσ hV b h.1.2, eOnly_subst V W σ hσ hV c h.2, Bool.and_self], rfl⟩
  | prim n args =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, List.all_eq_true] at h
      refine ⟨?_, rfl⟩
      simp only [Circ.substE, cOnly, List.all_eq_true, List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      exact eOnly_subst V W σ hσ hV e (h e he)
  | call n args m =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true, List.all_eq_true] at h
      refine ⟨?_, by simp [Circ.substE, callsA]⟩
      simp only [Circ.substE, cOnly, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      exact ⟨by rintro _ ⟨e, he, rfl⟩; exact eOnly_subst V W σ hσ hV e (h.1 e he),
        isId_subst σ m h.2⟩
  | cif c b ih | ctrl c b ih | embed c b ih =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih V W σ hσ0 hV h.2
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV c h.1, h1, Bool.and_self],
        by simp only [Circ.substE, callsA, h2]⟩
  | ite p a b iha ihb =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := iha V W σ hσ0 hV h.1.2
      obtain ⟨b1, b2⟩ := ihb V W σ hσ0 hV h.2
      exact ⟨by simp only [Circ.substE, cOnly, pOnly_subst V W σ hσ hV p h.1.1, a1, b1,
        Bool.and_self], by simp only [Circ.substE, callsA, a2, b2]⟩
  | seq a b iha ihb =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := iha V W σ hσ0 hV h.1
      obtain ⟨b1, b2⟩ := ihb V W σ hσ0 hV h.2
      exact ⟨by simp only [Circ.substE, cOnly, a1, b1, Bool.and_self],
        by simp only [Circ.substE, callsA, a2, b2]⟩
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih (v :: V) (v :: W) _ (fun p hp => hσ0 p (List.mem_filter.mp hp).1)
        (cover_bind V W σ v hV) h.2
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV lo h.1.1,
          eOnly_subst V W σ hσ hV hi h.1.2, h1, Bool.and_self],
        by simp only [Circ.substE, callsA, h2]⟩
  | forRangeDown v hi b ih =>
      intro V W σ hσ0 hV h
      have hσ := eOnly_closed W σ hσ0
      simp only [cOnly, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih (v :: V) (v :: W) _ (fun p hp => hσ0 p (List.mem_filter.mp hp).1)
        (cover_bind V W σ v hV) h.2
      exact ⟨by simp only [Circ.substE, cOnly, eOnly_subst V W σ hσ hV hi h.1, h1, Bool.and_self],
        by simp only [Circ.substE, callsA, h2]⟩

theorem callsIn_sub {genv : GadgetEnv} {R : List String} {c : Circ} (h : CallsIn genv R c)
    {c' : Circ} (hs : ∀ p ∈ callsA c', p ∈ callsA c) : CallsIn genv R c' :=
  fun p hp => h p (hs p hp)

/-! ### Replacing parameters by literals is binding them -/

/-- the literal substitution of a binding list -/
def litS (β : List (String × Nat)) : List (String × NExpr) := β.map (fun p => (p.1, NExpr.lit p.2))

theorem get_append_of_not_mem (β E : VarEnv) (s : String) (h : s ∉ β.map Prod.fst) :
    get (β ++ E) s = get E s := by
  induction β with
  | nil => rfl
  | cons p t ih =>
      have hp : p.1 ≠ s := fun e => h (by simp [e])
      rw [List.cons_append, get_cons, ite_eq_right hp]
      exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

theorem eval_var_litS (a : ArrEnv) (β : List (String × Nat)) (E : VarEnv) (s : String) :
    NExpr.eval E a ((NExpr.var s).subst (litS β)) = get (β ++ E) s := by
  induction β with
  | nil => simp [litS, NExpr.subst, NExpr.eval, get]
  | cons p t ih =>
      by_cases hp : p.1 = s
      · subst hp
        simp [litS, NExpr.subst, NExpr.eval, List.cons_append, get_cons]
      · have hb : (p.1 == s) = false := by simpa using! hp
        rw [List.cons_append, get_cons, ite_eq_right hp, ← ih]
        simp [litS, NExpr.subst, List.find?_cons, hb]

theorem eval_litS (a : ArrEnv) (β : List (String × Nat)) (E : VarEnv) :
    ∀ e : NExpr, NExpr.eval E a (e.subst (litS β)) = NExpr.eval (β ++ E) a e
  | .var s => by rw [eval_var_litS]; rfl
  | .lit _ => rfl
  | .add x y | .sub x y | .mul x y | .div x y | .pow x y | .mod x y => by
      simp only [NExpr.subst, NExpr.eval, eval_litS a β E x, eval_litS a β E y]
  | .idx n i => by simp only [NExpr.subst, NExpr.eval, eval_litS a β E i]
  | .ifLt x y p q => by
      simp only [NExpr.subst, NExpr.eval, eval_litS a β E x, eval_litS a β E y,
        eval_litS a β E p, eval_litS a β E q]
  | .tableMax n b => by simp only [NExpr.subst, NExpr.eval, eval_litS a β E b]
  | .recBand lo hi st => by
      simp only [NExpr.subst, NExpr.eval, eval_litS a β E lo, eval_litS a β E hi,
        eval_litS a β E st]

theorem peval_litS (a : ArrEnv) (β : List (String × Nat)) (E : VarEnv) (p : GPred) :
    (p.subst (litS β)).eval E a = p.eval (β ++ E) a := by
  cases p <;> simp only [GPred.subst, GPred.eval, eval_litS]

theorem litS_filter (β : List (String × Nat)) (v : String) :
    (litS β).filter (fun p => p.1 != v) = litS (β.filter (fun p => p.1 != v)) := by
  simp only [litS, List.filter_map]
  rfl

/-- binding a loop variable after the literals is binding it before them -/
theorem get_bind_swap (β : List (String × Nat)) (E : VarEnv) (v : String) (x : Nat)
    (s : String) :
    get (β.filter (fun p => p.1 != v) ++ (v, x) :: E) s = get ((v, x) :: (β ++ E)) s := by
  by_cases hs : v = s
  · subst hs
    rw [get_append_of_not_mem _ _ _ (by
      intro hm
      obtain ⟨p, hp, hpv⟩ := List.mem_map.mp hm
      have := (List.mem_filter.mp hp).2
      simp [hpv] at this), get_cons, get_cons]
    simp
  · rw [get_cons, ite_eq_right hs]
    induction β with
    | nil => rw [List.nil_append, List.filter_nil, List.nil_append, get_cons, ite_eq_right hs]
    | cons p t ih =>
        by_cases hpv : p.1 = v
        · have hf : (p :: t).filter (fun p => p.1 != v) = t.filter (fun p => p.1 != v) := by
            simp [List.filter_cons, hpv]
          have hps : p.1 ≠ s := fun e => hs (hpv ▸ e)
          rw [hf, ih, List.cons_append, get_cons, ite_eq_right hps]
        · have hf : (p :: t).filter (fun p => p.1 != v) = p :: t.filter (fun p => p.1 != v) := by
            simp [List.filter_cons, hpv]
          rw [hf, List.cons_append, List.cons_append, get_cons, get_cons, ih]

/-- dropping the bindings of one name leaves every other name's value -/
theorem get_filter_ne (β : List (String × Nat)) (E : VarEnv) (v s : String) (hs : s ≠ v) :
    get (β.filter (fun p => p.1 != v) ++ E) s = get (β ++ E) s := by
  induction β with
  | nil => rfl
  | cons p t ih =>
      by_cases hpv : p.1 = v
      · have hf : (p :: t).filter (fun p => p.1 != v) = t.filter (fun p => p.1 != v) := by
          simp [hpv]
        have hps : p.1 ≠ s := fun e => hs (by rw [← e]; exact hpv)
        rw [hf, ih, List.cons_append, get_cons, ite_eq_right hps]
      · have hf : (p :: t).filter (fun p => p.1 != v) = p :: t.filter (fun p => p.1 != v) := by
          simp [hpv]
        rw [hf, List.cons_append, List.cons_append, get_cons, get_cons, ih]

theorem substE_ground : ∀ (c : Circ) (σ : List (String × NExpr)), isGround c = true →
    c.substE σ = c := by
  intro c
  induction c with
  | cifPar => intro σ h; exact FormalRV.QParam.substE_of_isGround_cifPar σ h
  | skip => intro _ _; rfl
  | X q | H q =>
      intro σ h
      simp only [isGround] at h
      obtain ⟨n, rfl⟩ : ∃ n, q = .lit n := by cases q <;> simp_all [isLitE]
      rfl
  | CX x y | Rz x y | measure x y =>
      intro σ h
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨n, rfl⟩ : ∃ n, x = .lit n := by cases x <;> simp_all [isLitE]
      obtain ⟨k, rfl⟩ : ∃ k, y = .lit k := by cases y <;> simp_all [isLitE]
      rfl
  | CCX x y z =>
      intro σ h
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨n, rfl⟩ : ∃ n, x = .lit n := by cases x <;> simp_all [isLitE]
      obtain ⟨k, rfl⟩ : ∃ k, y = .lit k := by cases y <;> simp_all [isLitE]
      obtain ⟨j, rfl⟩ : ∃ j, z = .lit j := by cases z <;> simp_all [isLitE]
      rfl
  | prim n args =>
      intro σ h
      simp only [isGround, List.all_eq_true] at h
      simp only [Circ.substE, Circ.prim.injEq, true_and]
      conv_rhs => rw [← List.map_id args]
      refine List.map_congr_left (fun e he => ?_)
      obtain ⟨n, rfl⟩ : ∃ n, e = .lit n := by have := h e he; cases e <;> simp_all [isLitE]
      rfl
  | call _ _ _ => intro _ h; simp [isGround] at h
  | cif c b ih | ctrl c b ih | embed c b ih =>
      intro σ h
      simp only [isGround, Bool.and_eq_true] at h
      obtain ⟨n, rfl⟩ : ∃ n, c = .lit n := by cases c <;> simp_all [isLitE]
      simp only [Circ.substE, ih σ h.2]
      rfl
  | ite _ _ _ _ _ => intro _ h; simp [isGround] at h
  | seq x y ihx ihy =>
      intro σ h
      simp only [isGround, Bool.and_eq_true] at h
      simp only [Circ.substE, ihx σ h.1, ihy σ h.2]
  | forRange _ _ _ _ _ | forRangeH _ _ _ _ _ => intro _ h; simp [isGround] at h
  | forRangeDown _ _ _ _ => intro _ h; simp [isGround] at h

section inst
variable (genv : GadgetEnv) (R : List String) (hR : Closed genv R) (a : ArrEnv)
include hR

/-- a callee body with every parameter replaced by a literal reads no name -/
theorem callee_body (n : String) (d : GadgetDef) (hn : n ∈ R) (hd : genv.find n = some d)
    (vals : List Nat) (hl : d.params.length ≤ vals.length) :
    cOnly [] (d.body.substE (d.params.zip (vals.map NExpr.lit))) = true ∧
      CallsIn genv R (d.body.substE (d.params.zip (vals.map NExpr.lit))) := by
  obtain ⟨hb, hc⟩ := hR n hn d hd
  have hσ : ∀ p ∈ d.params.zip (vals.map NExpr.lit), eOnly [] p.2 = true := by
    intro p hp
    obtain ⟨x, -, hx⟩ := List.mem_map.mp (List.of_mem_zip hp).2
    rw [← hx]; rfl
  have hV : ∀ s ∈ d.params, s ∈ ([] : List String) ∨
      s ∈ (d.params.zip (vals.map NExpr.lit)).map Prod.fst := by
    intro s hs; right
    rw [List.map_fst_zip (by simpa using! hl)]; exact hs
  obtain ⟨h1, h2⟩ := cOnly_substE d.body d.params [] _ hσ hV hb
  exact ⟨h1, fun p hp => hc p (h2 ▸ hp)⟩

/-- elaboration reads the environment only at the names the circuit reads -/
theorem inst_env_congr : ∀ (f : Nat) (E1 E2 : VarEnv) (c : Circ) (V : List String),
    cOnly V c = true → CallsIn genv R c → (∀ s ∈ V, get E1 s = get E2 s) →
    Circ.instantiate genv a f E1 c = Circ.instantiate genv a f E2 c := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ f ih =>
    intro E1 E2 c V hc hcalls hE
    cases c with
    | cifPar v n k q b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        have hcb := callsIn_sub hcalls (c' := b) (fun q hq => hq)
        have hEx : ∀ x : Nat, ∀ s ∈ v :: V, get ((v, x) :: E1) s = get ((v, x) :: E2) s :=
          fun x s hs => by
            rw [get_cons, get_cons]
            split
            · rfl
            · rcases List.mem_cons.mp hs with rfl | hs
              · contradiction
              · exact hE s hs
        have hn := eval_eOnly V E1 E2 a hE n hc.1.1.1
        have hk : ∀ x : Nat, NExpr.eval ((v, x) :: E1) a k = NExpr.eval ((v, x) :: E2) a k :=
          fun x => eval_eOnly (v :: V) _ _ a (hEx x) k hc.1.1.2
        have hq : ∀ x : Nat, q.eval ((v, x) :: E1) a = q.eval ((v, x) :: E2) a :=
          fun x => peval_pOnly (v :: V) _ _ a (hEx x) q hc.1.2
        have hb0 : Circ.instantiate genv a f E1 b = Circ.instantiate genv a f E2 b :=
          ih E1 E2 b _ hc.2 hcb (fun s hs => hE s (List.mem_filter.mp hs).1)
        have hbx : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E1) b =
            Circ.instantiate genv a f ((v, x) :: E2) b :=
          fun x => ih _ _ b _ hc.2 hcb (fun s hs =>
            hEx x s (List.mem_cons_of_mem _ (List.mem_filter.mp hs).1))
        simp only [Circ.instantiate, hn, hk, hq, hb0, hbx]
    | skip => rfl
    | X q | H q =>
        simp only [cOnly] at hc
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE q hc]
    | CX x y | Rz x y | measure x y =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE x hc.1,
          eval_eOnly V E1 E2 a hE y hc.2]
    | CCX x y z =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE x hc.1.1,
          eval_eOnly V E1 E2 a hE y hc.1.2, eval_eOnly V E1 E2 a hE z hc.2]
    | prim n args =>
        simp only [cOnly, List.all_eq_true] at hc
        have e : args.map (fun e => NExpr.lit (NExpr.eval E1 a e)) =
            args.map (fun e => NExpr.lit (NExpr.eval E2 a e)) :=
          List.map_congr_left (fun e he => by rw [eval_eOnly V E1 E2 a hE e (hc e he)])
        simp only [Circ.instantiate, e]
    | call n args m =>
        simp only [cOnly, Bool.and_eq_true, List.all_eq_true] at hc
        have e : args.map (fun e => NExpr.lit (NExpr.eval E1 a e)) =
            args.map (fun e => NExpr.lit (NExpr.eval E2 a e)) :=
          List.map_congr_left (fun e he => by rw [eval_eOnly V E1 E2 a hE e (hc.1 e he)])
        obtain ⟨hn, har⟩ := hcalls _ List.mem_cons_self
        cases hd : genv.find (if isRev n then dropRev n else n) with
        | none => simp only [Circ.instantiate, hd]
        | some d =>
            have hl : d.params.length ≤ (args.map (fun e => NExpr.eval E2 a e)).length := by
              simpa using! har d hd
            obtain ⟨hb1, hb2⟩ := callee_body genv R hR _ d hn hd _ hl
            have hsig : d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval E2 a e))) =
                d.params.zip ((args.map (fun e => NExpr.eval E2 a e)).map NExpr.lit) := by
              rw [List.map_map]; rfl
            have k (E : VarEnv) : Circ.instantiate genv a (f + 1) E
                (.call n args m) = if isRev n then (Circ.instantiate genv a f E (d.body.substE
                  (d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval E a e)))))).reverse
                else Circ.instantiate genv a f E (d.body.substE
                  (d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval E a e))))) := by
              simp only [Circ.instantiate, hd, hc.2, ↓reduceIte]
            rw [k E1, k E2, e, ih E1 E2 _ [] (hsig ▸ hb1) (hsig ▸ hb2)
              (fun s hs => absurd hs List.not_mem_nil)]
    | cif c b | ctrl c b | embed c b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE c hc.1,
          ih E1 E2 b V hc.2 (callsIn_sub hcalls (fun p hp => hp)) hE]
    | ite p x y =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [Circ.instantiate, peval_pOnly V E1 E2 a hE p hc.1.1,
          ih E1 E2 x V hc.1.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])) hE,
          ih E1 E2 y V hc.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])) hE]
    | seq x y =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [Circ.instantiate,
          ih E1 E2 x V hc.1 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])) hE,
          ih E1 E2 y V hc.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])) hE]
    | forRange v lo hi b | forRangeH v lo hi b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        have hb : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E1) b =
            Circ.instantiate genv a f ((v, x) :: E2) b := fun x =>
          ih _ _ b (v :: V) hc.2 (callsIn_sub hcalls (fun q hq => hq)) (fun s hs => by
            rw [get_cons, get_cons]
            split
            · rfl
            · rcases List.mem_cons.mp hs with rfl | hs
              · contradiction
              · exact hE s hs)
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE lo hc.1.1,
          eval_eOnly V E1 E2 a hE hi hc.1.2, hb]
    | forRangeDown v hi b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        have hb : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E1) b =
            Circ.instantiate genv a f ((v, x) :: E2) b := fun x =>
          ih _ _ b (v :: V) hc.2 (callsIn_sub hcalls (fun q hq => hq)) (fun s hs => by
            rw [get_cons, get_cons]
            split
            · rfl
            · rcases List.mem_cons.mp hs with rfl | hs
              · contradiction
              · exact hE s hs)
        simp only [Circ.instantiate, eval_eOnly V E1 E2 a hE hi hc.1, hb]

/-- a fully elaborated body with its parameters replaced by literals is the body with them
bound in front of the caller's environment -/
theorem bridge : ∀ (f : Nat) (E : VarEnv) (c : Circ) (V : List String)
    (β : List (String × Nat)), groundAfter genv f c = true → cOnly V c = true →
    CallsIn genv R c →
    Circ.instantiate genv a f E (c.substE (litS β)) = Circ.instantiate genv a f (β ++ E) c := by
  intro f
  induction f with
  | zero =>
      intro E c V β hg _ _
      simp only [groundAfter] at hg
      show c.substE (litS β) = c
      exact substE_ground c _ hg
  | succ f ih =>
    intro E c V β hg hc hcalls
    cases c with
    | cifPar v n k q b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter] at hg
        have hcb := callsIn_sub hcalls (c' := b) (fun q hq => hq)
        have hkey : ∀ p ∈ litS (β.filter (fun p => p.1 != v)), p.1 ≠ v := by
          intro p hp
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
          simpa using! (List.mem_filter.mp hp0).2
        have hval : ∀ p ∈ litS (β.filter (fun p => p.1 != v)), v ∉ p.2.freeVars [] := by
          intro p hp
          obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
          exact fun hm => by cases hm
        have hpk : (Circ.parBody (b.substE (litS (β.filter (fun p => p.1 != v)))) &&
            !((Circ.freeVars [] (b.substE (litS (β.filter (fun p => p.1 != v))))).contains v)) =
            (Circ.parBody b && !((Circ.freeVars [] b).contains v)) :=
          FormalRV.QParam.parKeeps_substE v _ hkey hval b
        have hk : ∀ x : Nat, NExpr.eval (β.filter (fun p => p.1 != v) ++ (v, x) :: E) a k =
            NExpr.eval ((v, x) :: (β ++ E)) a k :=
          fun x => eval_eOnly (v :: V) _ _ a (fun s _ => get_bind_swap β E v x s) k hc.1.1.2
        have hq : ∀ x : Nat, q.eval (β.filter (fun p => p.1 != v) ++ (v, x) :: E) a =
            q.eval ((v, x) :: (β ++ E)) a :=
          fun x => peval_pOnly (v :: V) _ _ a (fun s _ => get_bind_swap β E v x s) q hc.1.2
        have hb0 : Circ.instantiate genv a f E (b.substE (litS (β.filter (fun p => p.1 != v)))) =
            Circ.instantiate genv a f (β ++ E) b := by
          rw [ih E b _ _ hg hc.2 hcb]
          exact inst_env_congr genv R hR a f _ _ b _ hc.2 hcb
            (fun s hs => get_filter_ne β E v s (by simpa using! (List.mem_filter.mp hs).2))
        have hbx : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E)
            (b.substE (litS (β.filter (fun p => p.1 != v)))) =
            Circ.instantiate genv a f ((v, x) :: (β ++ E)) b := fun x => by
          rw [ih ((v, x) :: E) b _ _ hg hc.2 hcb]
          exact inst_env_congr genv R hR a f _ _ b _ hc.2 hcb (fun s _ => get_bind_swap β E v x s)
        simp only [Circ.substE, litS_filter, Circ.instantiate, hpk, eval_litS, peval_litS, hk, hq,
          hb0, hbx]
    | skip => rfl
    | X q | H q => simp only [Circ.substE, Circ.instantiate, eval_litS]
    | CX x y | Rz x y | measure x y => simp only [Circ.substE, Circ.instantiate, eval_litS]
    | CCX x y z => simp only [Circ.substE, Circ.instantiate, eval_litS]
    | prim n args =>
        simp only [Circ.substE, Circ.instantiate, List.map_map]
        congr 1
        exact List.map_congr_left (fun e _ => by simp only [Function.comp, eval_litS])
    | call n args m =>
        simp only [cOnly, Bool.and_eq_true, List.all_eq_true] at hc
        obtain ⟨hn, har⟩ := hcalls _ List.mem_cons_self
        cases hd : genv.find (if isRev n then dropRev n else n) with
        | none => simp [groundAfter, hd] at hg
        | some d =>
            have e : (args.map (fun e => e.subst (litS β))).map
                (fun e => NExpr.lit (NExpr.eval E a e)) =
                args.map (fun e => NExpr.lit (NExpr.eval (β ++ E) a e)) := by
              simp only [List.map_map]
              exact List.map_congr_left (fun e _ => by simp only [Function.comp, eval_litS])
            have hl : d.params.length ≤ (args.map (fun e => NExpr.eval (β ++ E) a e)).length := by
              simpa using! har d hd
            obtain ⟨hb1, hb2⟩ := callee_body genv R hR _ d hn hd _ hl
            have hsig : d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval (β ++ E) a e))) =
                d.params.zip ((args.map (fun e => NExpr.eval (β ++ E) a e)).map NExpr.lit) := by
              rw [List.map_map]; rfl
            have hid : (m.subst (litS β)).isId = true := isId_subst _ m hc.2
            have k1 : Circ.instantiate genv a (f + 1) E
                (Circ.call n (args.map (fun e => e.subst (litS β))) (m.subst (litS β))) =
                if isRev n then (Circ.instantiate genv a f E (d.body.substE (d.params.zip
                  ((args.map (fun e => e.subst (litS β))).map
                    (fun e => NExpr.lit (NExpr.eval E a e)))))).reverse
                else Circ.instantiate genv a f E (d.body.substE (d.params.zip
                  ((args.map (fun e => e.subst (litS β))).map
                    (fun e => NExpr.lit (NExpr.eval E a e))))) := by
              simp only [Circ.instantiate, hd, hid, ↓reduceIte]
            have k2 : Circ.instantiate genv a (f + 1) (β ++ E) (Circ.call n args m) =
                if isRev n then (Circ.instantiate genv a f (β ++ E) (d.body.substE (d.params.zip
                  (args.map (fun e => NExpr.lit (NExpr.eval (β ++ E) a e)))))).reverse
                else Circ.instantiate genv a f (β ++ E) (d.body.substE (d.params.zip
                  (args.map (fun e => NExpr.lit (NExpr.eval (β ++ E) a e))))) := by
              simp only [Circ.instantiate, hd, hc.2, ↓reduceIte]
            simp only [Circ.substE]
            rw [k1, k2, e, inst_env_congr genv R hR a f E (β ++ E) _ [] (hsig ▸ hb1) (hsig ▸ hb2)
              (fun s hs => absurd hs List.not_mem_nil)]
    | cif c b | ctrl c b | embed c b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter] at hg
        simp only [Circ.substE, Circ.instantiate, eval_litS,
          ih E b V β hg hc.2 (callsIn_sub hcalls (fun p hp => hp))]
    | ite p x y =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter, Bool.and_eq_true] at hg
        simp only [Circ.substE, Circ.instantiate, peval_litS,
          ih E x V β hg.1 hc.1.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])),
          ih E y V β hg.2 hc.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq]))]
    | seq x y =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter, Bool.and_eq_true] at hg
        simp only [Circ.substE, Circ.instantiate,
          ih E x V β hg.1 hc.1 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq])),
          ih E y V β hg.2 hc.2 (callsIn_sub hcalls (fun q hq => by simp [callsA, hq]))]
    | forRange v lo hi b | forRangeH v lo hi b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter] at hg
        have hcb := callsIn_sub hcalls (c' := b) (fun q hq => hq)
        have hb : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E)
            (b.substE (litS (β.filter (fun p => p.1 != v)))) =
            Circ.instantiate genv a f ((v, x) :: (β ++ E)) b := fun x => by
          rw [ih ((v, x) :: E) b (v :: V) _ hg hc.2 hcb]
          exact inst_env_congr genv R hR a f _ _ b (v :: V) hc.2 hcb
            (fun s _ => get_bind_swap β E v x s)
        simp only [Circ.substE, Circ.instantiate, eval_litS, litS_filter, hb]
    | forRangeDown v hi b =>
        simp only [cOnly, Bool.and_eq_true] at hc
        simp only [groundAfter] at hg
        have hcb := callsIn_sub hcalls (c' := b) (fun q hq => hq)
        have hb : ∀ x : Nat, Circ.instantiate genv a f ((v, x) :: E)
            (b.substE (litS (β.filter (fun p => p.1 != v)))) =
            Circ.instantiate genv a f ((v, x) :: (β ++ E)) b := fun x => by
          rw [ih ((v, x) :: E) b (v :: V) _ hg hc.2 hcb]
          exact inst_env_congr genv R hR a f _ _ b (v :: V) hc.2 hcb
            (fun s _ => get_bind_swap β E v x s)
        simp only [Circ.substE, Circ.instantiate, eval_litS, litS_filter, hb]

end inst

end FormalRV.Audit.Gidney2025.EnvLower
