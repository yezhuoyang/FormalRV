import FormalRV.Shor.Program.GateLangLower

/-!
# Table-free circuits lower alike under every array environment

A circuit that reads no table, over a gadget closure that reads none either, elaborates and lowers alike
under every array environment. This module defines the table-free expressions, predicates and circuits
(`eAF`, `pAF`, `cAF`), the closure condition `Closed` on a set of gadgets, and the covering condition
`Good`, and proves `lower_congr`: a covered circuit elaborates and lowers alike under every array
environment.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.ArrFreeLower

open FormalRV.Shor.Program.GateLang
open FormalRV.Symbolic (NExpr)

/-- an expression reads no table -/
def eAF : NExpr → Bool
  | .var _ => true
  | .lit _ => true
  | .add a b => eAF a && eAF b
  | .sub a b => eAF a && eAF b
  | .mul a b => eAF a && eAF b
  | .div a b => eAF a && eAF b
  | .pow a b => eAF a && eAF b
  | .mod a b => eAF a && eAF b
  | .idx _ _ => false
  | .ifLt x y a b => eAF x && eAF y && eAF a && eAF b
  | .tableMax _ _ => false
  | .recBand _ _ _ => false

theorem eval_eAF (env : VarEnv) (a1 a2 : ArrEnv) :
    ∀ e : NExpr, eAF e = true → NExpr.eval env a1 e = NExpr.eval env a2 e
  | .var _, _ => rfl
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [eAF, Bool.and_eq_true] at h
      simp only [NExpr.eval, eval_eAF env a1 a2 a h.1, eval_eAF env a1 a2 b h.2]
  | .ifLt x y a b, h => by
      simp only [eAF, Bool.and_eq_true] at h
      simp only [NExpr.eval, eval_eAF env a1 a2 x h.1.1.1, eval_eAF env a1 a2 y h.1.1.2,
        eval_eAF env a1 a2 a h.1.2, eval_eAF env a1 a2 b h.2]
  | .idx _ _, h => by simp [eAF] at h
  | .tableMax _ _, h => by simp [eAF] at h
  | .recBand _ _ _, h => by simp [eAF] at h

theorem eAF_subst (σ : List (String × NExpr)) (hσ : ∀ p ∈ σ, eAF p.2 = true) :
    ∀ e : NExpr, eAF e = true → eAF (e.subst σ) = true
  | .var s, _ => by
      simp only [NExpr.subst]
      cases hf : σ.find? (fun p => p.1 == s) with
      | none => rfl
      | some p => exact hσ p (List.mem_of_find?_eq_some hf)
  | .lit _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .div a b, h | .pow a b, h | .mod a b, h => by
      simp only [eAF, Bool.and_eq_true] at h
      simp only [NExpr.subst, eAF, eAF_subst σ hσ a h.1, eAF_subst σ hσ b h.2, Bool.and_self]
  | .ifLt x y a b, h => by
      simp only [eAF, Bool.and_eq_true] at h
      simp only [NExpr.subst, eAF, eAF_subst σ hσ x h.1.1.1, eAF_subst σ hσ y h.1.1.2,
        eAF_subst σ hσ a h.1.2, eAF_subst σ hσ b h.2, Bool.and_self]
  | .idx _ _, h => by simp [eAF] at h
  | .tableMax _ _, h => by simp [eAF] at h
  | .recBand _ _ _, h => by simp [eAF] at h

/-- a predicate reads no table -/
def pAF : GPred → Bool
  | .testBit c n => eAF c && eAF n
  | .isZero e => eAF e
  | .nonzero e => eAF e

theorem peval_pAF (env : VarEnv) (a1 a2 : ArrEnv) (p : GPred) (h : pAF p = true) :
    p.eval env a1 = p.eval env a2 := by
  cases p with
  | testBit c n =>
      simp only [pAF, Bool.and_eq_true] at h
      simp only [GPred.eval, eval_eAF env a1 a2 c h.1, eval_eAF env a1 a2 n h.2]
  | isZero e => simp only [pAF] at h; simp only [GPred.eval, eval_eAF env a1 a2 e h]
  | nonzero e => simp only [pAF] at h; simp only [GPred.eval, eval_eAF env a1 a2 e h]

theorem pAF_subst (σ : List (String × NExpr)) (hσ : ∀ p ∈ σ, eAF p.2 = true) (p : GPred)
    (h : pAF p = true) : pAF (p.subst σ) = true := by
  cases p with
  | testBit c n =>
      simp only [pAF, Bool.and_eq_true] at h
      simp only [GPred.subst, pAF, eAF_subst σ hσ c h.1, eAF_subst σ hσ n h.2, Bool.and_self]
  | isZero e => simp only [pAF] at h; exact eAF_subst σ hσ e h
  | nonzero e => simp only [pAF] at h; exact eAF_subst σ hσ e h

/-- a circuit reads no table and places every call by the identity -/
def cAF : Circ → Bool
  | .skip => true
  | .X q => eAF q
  | .CX a b => eAF a && eAF b
  | .CCX a b c => eAF a && eAF b && eAF c
  | .H q => eAF q
  | .Rz q k => eAF q && eAF k
  | .measure q c => eAF q && eAF c
  | .cif c b => eAF c && cAF b
  | .cifPar _ _ _ _ _ => false
  | .prim _ args => args.all eAF
  | .call _ args m => args.all eAF && m.isId
  | .ctrl c b => eAF c && cAF b
  | .embed o b => eAF o && cAF b
  | .ite p a b => pAF p && cAF a && cAF b
  | .seq a b => cAF a && cAF b
  | .forRange _ lo hi b => eAF lo && eAF hi && cAF b
  | .forRangeH _ lo hi b => eAF lo && eAF hi && cAF b
  | .forRangeDown _ hi b => eAF hi && cAF b

/-- the gadget names a circuit calls, direction stripped -/
def callsOf : Circ → List String
  | .call n _ _ => [if isRev n then dropRev n else n]
  | .cif _ b | .ctrl _ b | .embed _ b | .cifPar _ _ _ _ b => callsOf b
  | .ite _ a b | .seq a b => callsOf a ++ callsOf b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => callsOf b
  | _ => []

/-- `R` is closed: every gadget named in it reads no table and calls only gadgets named in it -/
def Closed (genv : GadgetEnv) (R : List String) : Prop :=
  ∀ n ∈ R, ∀ d, genv.find n = some d → cAF d.body = true ∧ ∀ m ∈ callsOf d.body, m ∈ R

instance (genv : GadgetEnv) (R : List String) : Decidable (Closed genv R) := by
  unfold Closed; infer_instance

theorem isId_subst (σ : List (String × NExpr)) (m : MapExpr) (h : m.isId = true) :
    (m.subst σ).isId = true := by
  match m, h with
  | .gen (.var s), h =>
      simp only [MapExpr.isId, beq_iff_eq] at h
      subst h
      simp only [MapExpr.subst, NExpr.subst]
      have hn : (σ.filter (fun p => p.1 != idxVar)).find? (fun p => p.1 == idxVar) = none := by
        rw [List.find?_eq_none]
        intro p hp
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
        simpa using! hp.2
      rw [hn]
      simp [MapExpr.isId]

theorem cAF_substE : ∀ (c : Circ) (σ : List (String × NExpr)), (∀ p ∈ σ, eAF p.2 = true) →
    cAF c = true → cAF (c.substE σ) = true ∧ callsOf (c.substE σ) = callsOf c := by
  intro c
  induction c with
  | cifPar => intros; simp_all [cAF]
  | skip => intro σ _ h; exact ⟨h, rfl⟩
  | X q => intro σ hσ h; simp only [cAF] at h; exact ⟨eAF_subst σ hσ q h, rfl⟩
  | H q => intro σ hσ h; simp only [cAF] at h; exact ⟨eAF_subst σ hσ q h, rfl⟩
  | CX a b | Rz a b | measure a b =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      exact ⟨by simp only [Circ.substE, cAF, eAF_subst σ hσ a h.1, eAF_subst σ hσ b h.2,
        Bool.and_self], rfl⟩
  | CCX a b c =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      exact ⟨by simp only [Circ.substE, cAF, eAF_subst σ hσ a h.1.1, eAF_subst σ hσ b h.1.2,
        eAF_subst σ hσ c h.2, Bool.and_self], rfl⟩
  | prim n args =>
      intro σ hσ h
      simp only [cAF, List.all_eq_true] at h
      refine ⟨?_, rfl⟩
      simp only [Circ.substE, cAF, List.all_eq_true, List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      exact eAF_subst σ hσ e (h e he)
  | call n args m =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true, List.all_eq_true] at h
      refine ⟨?_, rfl⟩
      simp only [Circ.substE, cAF, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      exact ⟨by rintro _ ⟨e, he, rfl⟩; exact eAF_subst σ hσ e (h.1 e he), isId_subst σ m h.2⟩
  | cif c b ih | ctrl c b ih | embed c b ih =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := ih σ hσ h.2
      exact ⟨by simp only [Circ.substE, cAF, eAF_subst σ hσ c h.1, h1, Bool.and_self],
        by simp only [Circ.substE, callsOf, h2]⟩
  | ite p a b iha ihb =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := iha σ hσ h.1.2
      obtain ⟨b1, b2⟩ := ihb σ hσ h.2
      exact ⟨by simp only [Circ.substE, cAF, pAF_subst σ hσ p h.1.1, a1, b1, Bool.and_self],
        by simp only [Circ.substE, callsOf, a2, b2]⟩
  | seq a b iha ihb =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      obtain ⟨a1, a2⟩ := iha σ hσ h.1
      obtain ⟨b1, b2⟩ := ihb σ hσ h.2
      exact ⟨by simp only [Circ.substE, cAF, a1, b1, Bool.and_self],
        by simp only [Circ.substE, callsOf, a2, b2]⟩
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      have hσ' : ∀ p ∈ σ.filter (fun p => p.1 != v), eAF p.2 = true :=
        fun p hp => hσ p (List.mem_filter.mp hp).1
      obtain ⟨h1, h2⟩ := ih _ hσ' h.2
      exact ⟨by simp only [Circ.substE, cAF, eAF_subst σ hσ lo h.1.1, eAF_subst σ hσ hi h.1.2,
          h1, Bool.and_self], by simp only [Circ.substE, callsOf, h2]⟩
  | forRangeDown v hi b ih =>
      intro σ hσ h
      simp only [cAF, Bool.and_eq_true] at h
      have hσ' : ∀ p ∈ σ.filter (fun p => p.1 != v), eAF p.2 = true :=
        fun p hp => hσ p (List.mem_filter.mp hp).1
      obtain ⟨h1, h2⟩ := ih _ hσ' h.2
      exact ⟨by simp only [Circ.substE, cAF, eAF_subst σ hσ hi h.1, h1, Bool.and_self],
        by simp only [Circ.substE, callsOf, h2]⟩

theorem cAF_reverse : ∀ c : Circ, cAF c = true → cAF c.reverse = true := by
  intro c
  induction c with
  | cifPar => intros; simp_all [cAF]
  | skip | X _ | CX _ _ | CCX _ _ _ | H _ | Rz _ _ | measure _ _ | prim _ _ | call _ _ _ =>
      intro h; exact h
  | cif c b ih | ctrl c b ih | embed c b ih =>
      intro h
      simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.reverse, cAF, h.1, ih h.2, Bool.and_self]
  | ite p a b iha ihb =>
      intro h
      simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.reverse, cAF, h.1.1, iha h.1.2, ihb h.2, Bool.and_self]
  | seq a b iha ihb =>
      intro h
      simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.reverse, cAF, iha h.1, ihb h.2, Bool.and_self]
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro h
      simp only [cAF, Bool.and_eq_true] at h
      have hσ : ∀ p ∈ [(v, NExpr.sub (NExpr.sub (NExpr.add lo hi) (NExpr.lit 1)) (NExpr.var v))],
          eAF p.2 = true := by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        simp [eAF, h.1.1, h.1.2]
      simp only [Circ.reverse, cAF, h.1.1, h.1.2, (cAF_substE _ _ hσ (ih h.2)).1, Bool.and_self]
  | forRangeDown v hi b ih =>
      intro h
      simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.reverse, cAF, eAF, h.1, ih h.2, Bool.and_self]

theorem cAF_foldl_seq (g : Nat → Circ) : ∀ (l : List Nat) (init : Circ), cAF init = true →
    (∀ k ∈ l, cAF (g k) = true) → cAF (l.foldl (fun acc k => Circ.seq acc (g k)) init) = true
  | [], _, h0, _ => h0
  | k :: l, init, h0, hg => by
      simp only [List.foldl_cons]
      refine cAF_foldl_seq g l _ ?_ (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      simp only [cAF, h0, hg k List.mem_cons_self, Bool.and_self]

theorem cAF_foldr_seq (g : Nat → Circ) : ∀ (l : List Nat) (init : Circ), cAF init = true →
    (∀ k ∈ l, cAF (g k) = true) → cAF (l.foldr (fun k acc => Circ.seq (g k) acc) init) = true
  | [], _, h0, _ => h0
  | k :: l, init, h0, hg => by
      simp only [List.foldr_cons, cAF, hg k List.mem_cons_self, Bool.true_and]
      exact cAF_foldr_seq g l init h0 (fun j hj => hg j (List.mem_cons_of_mem _ hj))

/-! ### Elaboration -/

section inst
variable (genv : GadgetEnv) (R : List String) (hR : Closed genv R) (a1 a2 : ArrEnv)
include hR

/-- a circuit the closure covers -/
def Good (c : Circ) : Prop := cAF c = true ∧ ∀ n ∈ callsOf c, n ∈ R

omit hR in
theorem good_parts {c : Circ} (h : Good R c) : cAF c = true ∧ ∀ n ∈ callsOf c, n ∈ R := h

/-- elaboration does not read the array environment -/
theorem inst_congr : ∀ (f : Nat) (env : VarEnv) (c : Circ), Good R c →
    Circ.instantiate genv a1 f env c = Circ.instantiate genv a2 f env c ∧
      cAF (Circ.instantiate genv a1 f env c) = true := by
  intro f
  induction f with
  | zero => intro env c h; exact ⟨rfl, h.1⟩
  | succ f ih =>
    intro env c h
    obtain ⟨hc, hn⟩ := h
    cases c with
    | cifPar => simp [cAF] at hc
    | skip => exact ⟨rfl, rfl⟩
    | X q =>
        simp only [cAF] at hc
        exact ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 q hc], rfl⟩
    | H q =>
        simp only [cAF] at hc
        exact ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 q hc], rfl⟩
    | CX a b | Rz a b | measure a b =>
        simp only [cAF, Bool.and_eq_true] at hc
        exact ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 a hc.1,
          eval_eAF env a1 a2 b hc.2], rfl⟩
    | CCX a b d =>
        simp only [cAF, Bool.and_eq_true] at hc
        exact ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 a hc.1.1,
          eval_eAF env a1 a2 b hc.1.2, eval_eAF env a1 a2 d hc.2], rfl⟩
    | prim n args =>
        simp only [cAF, List.all_eq_true] at hc
        have e : args.map (fun e => NExpr.lit (NExpr.eval env a1 e)) =
            args.map (fun e => NExpr.lit (NExpr.eval env a2 e)) :=
          List.map_congr_left (fun e he => by rw [eval_eAF env a1 a2 e (hc e he)])
        refine ⟨by simp only [Circ.instantiate, e], ?_⟩
        simp only [Circ.instantiate, cAF, List.all_eq_true, List.mem_map]
        rintro _ ⟨x, -, rfl⟩
        rfl
    | call n args m =>
        simp only [cAF, Bool.and_eq_true, List.all_eq_true] at hc
        have e : args.map (fun e => NExpr.lit (NExpr.eval env a1 e)) =
            args.map (fun e => NExpr.lit (NExpr.eval env a2 e)) :=
          List.map_congr_left (fun e he => by rw [eval_eAF env a1 a2 e (hc.1 e he)])
        cases hd : genv.find (if isRev n then dropRev n else n) with
        | none =>
            have k (a : ArrEnv) : Circ.instantiate genv a (f + 1) env (.call n args m) =
                .call n args m := by simp only [Circ.instantiate, hd]
            rw [k a1, k a2]
            refine ⟨rfl, ?_⟩
            simp only [cAF, Bool.and_eq_true, List.all_eq_true]
            exact ⟨hc.1, hc.2⟩
        | some d =>
            have hmem : (if isRev n then dropRev n else n) ∈ R := hn _ (by simp [callsOf])
            obtain ⟨hb, hcalls⟩ := hR _ hmem d hd
            have hσ : ∀ p ∈ d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval env a2 e))),
                eAF p.2 = true := by
              intro p hp
              obtain ⟨x, -, hx⟩ := List.mem_map.mp (List.of_mem_zip hp).2
              rw [← hx]; rfl
            obtain ⟨hs1, hs2⟩ := cAF_substE d.body _ hσ hb
            obtain ⟨i1, i2⟩ := ih env _ ⟨hs1, by rw [hs2]; exact hcalls⟩
            have k (a : ArrEnv) : Circ.instantiate genv a (f + 1) env (.call n args m) =
                if isRev n then (Circ.instantiate genv a f env (d.body.substE
                  (d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval env a e)))))).reverse
                else Circ.instantiate genv a f env (d.body.substE
                  (d.params.zip (args.map (fun e => NExpr.lit (NExpr.eval env a e))))) := by
              simp only [Circ.instantiate, hd, hc.2, ↓reduceIte]
            rw [k a1, k a2, e, i1]
            refine ⟨rfl, ?_⟩
            split
            · exact cAF_reverse _ (i1 ▸ i2)
            · exact i1 ▸ i2
    | cif c b =>
        simp only [cAF, Bool.and_eq_true] at hc
        obtain ⟨i1, i2⟩ := ih env b ⟨hc.2, fun n hm => hn n hm⟩
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 c hc.1, i1], ?_⟩
        simp only [Circ.instantiate, cAF, eAF, Bool.true_and]
        exact i2
    | ctrl c b =>
        simp only [cAF, Bool.and_eq_true] at hc
        obtain ⟨i1, i2⟩ := ih env b ⟨hc.2, fun n hm => hn n hm⟩
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 c hc.1, i1], ?_⟩
        simp only [Circ.instantiate, cAF, eAF, Bool.true_and]
        exact i2
    | embed c b =>
        simp only [cAF, Bool.and_eq_true] at hc
        obtain ⟨i1, i2⟩ := ih env b ⟨hc.2, fun n hm => hn n hm⟩
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 c hc.1, i1], ?_⟩
        simp only [Circ.instantiate, cAF, eAF, Bool.true_and]
        exact i2
    | ite p a b =>
        simp only [cAF, Bool.and_eq_true] at hc
        obtain ⟨i1, i2⟩ := ih env a ⟨hc.1.2, fun n hm => hn n (by simp [callsOf, hm])⟩
        obtain ⟨j1, j2⟩ := ih env b ⟨hc.2, fun n hm => hn n (by simp [callsOf, hm])⟩
        refine ⟨by simp only [Circ.instantiate, peval_pAF env a1 a2 p hc.1.1, i1, j1], ?_⟩
        simp only [Circ.instantiate]
        split
        · exact i2
        · exact j2
    | seq a b =>
        simp only [cAF, Bool.and_eq_true] at hc
        obtain ⟨i1, i2⟩ := ih env a ⟨hc.1, fun n hm => hn n (by simp [callsOf, hm])⟩
        obtain ⟨j1, j2⟩ := ih env b ⟨hc.2, fun n hm => hn n (by simp [callsOf, hm])⟩
        refine ⟨by simp only [Circ.instantiate, i1, j1], ?_⟩
        simp only [Circ.instantiate, cAF, Bool.and_eq_true]
        exact ⟨i2, j2⟩
    | forRange v lo hi b =>
        simp only [cAF, Bool.and_eq_true] at hc
        have hb : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b ∧
            cAF (Circ.instantiate genv a1 f env' b) = true :=
          fun env' => ih env' b ⟨hc.2, fun n' hm => hn n' hm⟩
        have hb1 : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b :=
          fun env' => (hb env').1
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 lo hc.1.1,
          eval_eAF env a1 a2 hi hc.1.2, hb1], ?_⟩
        simp only [Circ.instantiate]
        exact cAF_foldl_seq _ _ _ rfl (fun k _ => (hb _).2)
    | forRangeH v lo hi b =>
        simp only [cAF, Bool.and_eq_true] at hc
        have hb : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b ∧
            cAF (Circ.instantiate genv a1 f env' b) = true :=
          fun env' => ih env' b ⟨hc.2, fun n' hm => hn n' hm⟩
        have hb1 : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b :=
          fun env' => (hb env').1
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 lo hc.1.1,
          eval_eAF env a1 a2 hi hc.1.2, hb1], ?_⟩
        simp only [Circ.instantiate]
        exact cAF_foldr_seq _ _ _ rfl (fun k _ => (hb _).2)
    | forRangeDown v hi b =>
        simp only [cAF, Bool.and_eq_true] at hc
        have hb : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b ∧
            cAF (Circ.instantiate genv a1 f env' b) = true :=
          fun env' => ih env' b ⟨hc.2, fun n' hm => hn n' hm⟩
        have hb1 : ∀ env', Circ.instantiate genv a1 f env' b = Circ.instantiate genv a2 f env' b :=
          fun env' => (hb env').1
        refine ⟨by simp only [Circ.instantiate, eval_eAF env a1 a2 hi hc.1, hb1], ?_⟩
        simp only [Circ.instantiate]
        exact cAF_foldl_seq _ _ _ rfl (fun k _ => (hb _).2)

end inst

/-! ### Lowering -/

theorem toBaseCom_ctrl (a : ArrEnv) (dim : Nat) (q : GExpr) (b : Circ)
    (hb : ¬ ∃ t k, b = .Rz t k) (env : VarEnv) (off : Nat) :
    (Circ.ctrl q b).toBaseCom a dim env off =
      match b.toBaseCom a dim env off with
      | some bc => FormalRV.Framework.Com.control? (off + q.eval env a) bc
      | none => none := by
  cases b <;> first | rfl | exact absurd ⟨_, _, rfl⟩ hb

/-- lowering does not read the array environment -/
theorem toBaseCom_congr (a1 a2 : ArrEnv) (dim : Nat) :
    ∀ c : Circ, cAF c = true → ∀ (env : VarEnv) (off : Nat),
      c.toBaseCom a1 dim env off = c.toBaseCom a2 dim env off := by
  intro c
  induction c with
  | cifPar => intros; simp_all [cAF]
  | skip => intro _ _ _; rfl
  | X q =>
      intro h env off; simp only [cAF] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 q h]
  | H q =>
      intro h env off; simp only [cAF] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 q h]
  | CX a b | Rz a b | measure a b =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 a h.1, eval_eAF env a1 a2 b h.2]
  | CCX a b c =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 a h.1.1, eval_eAF env a1 a2 b h.1.2,
        eval_eAF env a1 a2 c h.2]
  | prim _ _ => intro _ _ _; rfl
  | call _ _ _ => intro _ _ _; rfl
  | cif c b ih =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 c h.1, ih h.2 env off]
  | ctrl q b ih =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      by_cases hr : ∃ t k, b = .Rz t k
      · obtain ⟨t, k, rfl⟩ := hr
        simp only [cAF, Bool.and_eq_true] at h
        simp only [Circ.toBaseCom, eval_eAF env a1 a2 q h.1, eval_eAF env a1 a2 t h.2.1,
          eval_eAF env a1 a2 k h.2.2]
      · rw [toBaseCom_ctrl a1 dim q b hr, toBaseCom_ctrl a2 dim q b hr, ih h.2 env off,
          eval_eAF env a1 a2 q h.1]
  | embed o b ih =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 o h.1, ih h.2]
  | ite p a b iha ihb =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, peval_pAF env a1 a2 p h.1.1, iha h.1.2 env off, ihb h.2 env off]
  | seq a b iha ihb =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      simp only [Circ.toBaseCom, iha h.1 env off, ihb h.2 env off]
  | forRange v lo hi b ih | forRangeH v lo hi b ih =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      have hb : ∀ env', b.toBaseCom a1 dim env' off = b.toBaseCom a2 dim env' off :=
        fun env' => ih h.2 env' off
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 lo h.1.1, eval_eAF env a1 a2 hi h.1.2, hb]
  | forRangeDown v hi b ih =>
      intro h env off; simp only [cAF, Bool.and_eq_true] at h
      have hb : ∀ env', b.toBaseCom a1 dim env' off = b.toBaseCom a2 dim env' off :=
        fun env' => ih h.2 env' off
      simp only [Circ.toBaseCom, eval_eAF env a1 a2 hi h.1, hb]

/-- a covered circuit elaborates and lowers alike under every array environment -/
theorem lower_congr (genv : GadgetEnv) (R : List String) (hR : Closed genv R) (a1 a2 : ArrEnv)
    (f : Nat) (env : VarEnv) (c : Circ) (hc : Good R c) (dim : Nat) (venv : VarEnv) (off : Nat) :
    (Circ.instantiate genv a1 f env c).toBaseCom a1 dim venv off =
      (Circ.instantiate genv a2 f env c).toBaseCom a2 dim venv off := by
  obtain ⟨e, h⟩ := inst_congr genv R hR a1 a2 f env c hc
  rw [toBaseCom_congr a1 a2 dim _ h venv off, e]

end FormalRV.Audit.Gidney2025.ArrFreeLower
