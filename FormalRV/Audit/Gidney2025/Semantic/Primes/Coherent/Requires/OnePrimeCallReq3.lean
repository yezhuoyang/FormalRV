import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq2

/-!
# Call `requires` of the third loop at every reading

This module derives the third loop's `requires` at its call context `ctx3` and at every reading from the
unit's `requires` (`req3`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareLoop3Coherent (draft)
open Subst

/-- the value tree of a numeric clause, one extra leaf `hx` tried first -/
macro "valnx " hv:term "," hw:term "," hx:term : tactic => `(tactic| repeat' (first
  | exact $hx
  | exact evalF_lit_any _ _ _ _
  | exact valN_var _ _ _ _ _ ($hv _ (by decide))
  | exact valN_var _ _ _ _ _ ($hw _)
  | apply evalF_add_nat
  | apply evalF_mul_nat
  | apply valN_sub
  | apply valN_pow
  | apply valN_fdiv
  | apply valN_mod))

/-- tables are read off the arrays alone -/
theorem at_of_arrs {TB : Tables} {c d : Ctx} (h : TB.At c) (e : d.arrs = c.arrs) : TB.At d := by
  unfold HoareDlogTables.Tables.At Ctx.lookupArr at *
  rw [e]; exact h

theorem lookupVar_rbase (c : Ctx) (r : Nat) (s : String) :
    ({ c with rbase := r } : Ctx).lookupVar s = c.lookupVar s := rfl

theorem w3v_ne (TB : Tables) (v : String → Nat) (s : String) (h : s ∉ ["modulus", "tOff", "recBase", "cb"]) :
    w3v TB v s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold w3v
  split <;> simp_all

/-- the third loop's call context before its record base -/
def ctx3b (TB : Tables) (c : Ctx) (v : String → Nat) : Ctx :=
  (((c.withVar "modulus" (w3v TB v "modulus" : ℂ)).withVar "tOff" (w3v TB v "tOff" : ℂ)).withVar
    "recBase" (w3v TB v "recBase" : ℂ)).withVar "cb" (w3v TB v "cb" : ℂ)

/-- the third loop's call context: its records read from `top` -/
def ctx3 (TB : Tables) (c : Ctx) (v : String → Nat) : Ctx := { ctx3b TB c v with rbase := v "top" }

theorem ctx3_values (TB : Tables) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (ctx3 TB c v).lookupVar s = (w3v TB v s : ℂ) := by
  intro s
  unfold ctx3
  rw [lookupVar_rbase]
  unfold ctx3b
  rw [lookupVar_withVar, lookupVar_withVar, lookupVar_withVar, lookupVar_withVar, hv]
  by_cases h1 : "cb" = s
  · subst h1; rfl
  · by_cases h2 : "recBase" = s
    · subst h2; rfl
    · by_cases h3 : "tOff" = s
      · subst h3; rfl
      · by_cases h4 : "modulus" = s
        · subst h4; rfl
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
            w3v_ne TB v s (by simp; exact ⟨Ne.symm h4, Ne.symm h3, Ne.symm h2, Ne.symm h1⟩)]

theorem ctx3_recBase (TB : Tables) (c : Ctx) (v : String → Nat) : (ctx3 TB c v).recBase = w3v TB v "top" := rfl

section loop3
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : OPNum v)
  (hr : SProp'.holds gDefs FL c oprow.requires) (k : Nat) (α : ℕ → ℂ)
include hFL hv hT N hr

/-- the third loop's `requires` at its call context, at every reading -/
theorem req3 : SProp'.holds HoareLoop3Coherent.l3Defs FL
    (ampC ((ctx3 TB c v).withVar "rec" (k : ℂ)) α) draft.requires := by
  show SProp'.holds gDefs FL _ draft.requires
  set c3 := ampC ((ctx3 TB c v).withVar "rec" (k : ℂ)) α with hc3
  have hw : ∀ s, c3.lookupVar s = (Symbolic.Env.update (w3v TB v) "rec" k s : ℂ) :=
    bind_values _ _ (ctx3_values TB c v hv) "rec" k
  have hne (s : String) (hs : s ∉ ["modulus", "tOff", "recBase", "cb", "rec"]) :
      Symbolic.Env.update (w3v TB v) "rec" k s = v s := by
    have h' : s ≠ "rec" := fun e => hs (by simp [e])
    simp only [Symbolic.Env.update, ite_eq_right h']
    exact w3v_ne TB v s (fun hm => hs (by simp at hm ⊢; tauto))
  have hvv : ∀ s, s ∉ ["modulus", "tOff", "recBase", "cb", "rec"] →
      c3.lookupVar s = (v s : ℂ) := fun s hs => by rw [hw, hne s hs]
  have hpA : SExpr.evalF gDefs FL c3 (.app "pAt" [.var "i"]) = ((TB.pr (v "i") : Nat) : ℂ) :=
    pAt_at c TB v hv FL hFL c3 (hvv "i" (by decide)) hT
  have hlaw (n m : Nat) (hm : sbP [("tOff", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
      (conj n draft.requires) = conj m oprow.requires)
      (hok : okP gDefs ["modulus", "tOff", "recBase", "cb", "rec"]
        ["modulus", "tOff", "recBase", "cb", "rec", "i", "primeStride", "offL3c"]
        [("tOff", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
        (conj n draft.requires) = true) :
      SProp'.holds gDefs FL c3 (conj n draft.requires) := by
    refine transportA gDefs ["modulus", "tOff", "recBase", "cb", "rec"]
      ["modulus", "tOff", "recBase", "cb", "rec", "i", "primeStride", "offL3c"]
      [("tOff", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])] FL v
      (Symbolic.Env.update (w3v TB v) "rec" k) (by decide) (by decide)
      (lookup_keys _ _ (by decide)) _ hok c3 c ?_ ?_ (fun s _ _ => hv s) ?_ ?_
    · intro c2 ha2 h2 x t hx
      have hmem := lookup_some _ _ _ hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide))
          (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      · exact pAt_at c TB v hv FL hFL c2 (h2 _ (by decide) (by decide))
          (at_of_arrs hT ha2)
    · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => hne s hs) rfl rfl
    · intro s _; exact hw s
    · rw [hm]; exact holds_conj _ _ _ m _ hr
  have hl1 := hlaw 21 51 rfl (by decide)
  have hl2 := hlaw 22 52 rfl (by decide)
  obtain ⟨hp, -, hpl⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := N.W3a2; have := N.ell2; have := N.w3pos; have := N.ellW3; have := N.w3D
  have := N.resW; have := N.addr_pp3; have := N.pp_top3
  have := g.dlog_acc; have := g.acc_res; have := g.res_help; have := g.help_addr
  have := g.top_dim; have := g.top_cb; have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have hW3b : 0 < v "W3b" := by
    have e := N.ellW3
    rcases Nat.eq_zero_or_pos (v "W3b") with h | h
    · rw [h, zero_mul] at e; omega
    · exact h
  have : v "cb" ≤ cb3 v := by unfold cb3 cb2; omega
  have : cb3 v + HoareLoop3Coherent.spanN v ≤ v "cb" + pW v := by unfold pW cb3 cb2; omega
  have : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have e1 : Symbolic.Env.update (w3v TB v) "rec" k "cb" = cb3 v := rfl
  have e2 : Symbolic.Env.update (w3v TB v) "rec" k "recBase" = rb v := rfl
  have e3 : Symbolic.Env.update (w3v TB v) "rec" k "modulus" = TB.pr (v "i") := rfl
  have e4 : Symbolic.Env.update (w3v TB v) "rec" k "tOff" = v "i" * v "primeStride" + v "offL3c" := rfl
  unfold HoareLoop3Coherent.draft
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hl1, hl2, ?_⟩
  all_goals first
    | (apply holds_le <;> valnx hvv, hw, hpA
       all_goals first | omega | (simp only [e1, e2, e3, HoareLoop3Coherent.spanN] at *; omega))
    | (apply holds_lt <;> valnx hvv, hw, hpA
       all_goals first | omega | (simp only [e1, e2, e3, HoareLoop3Coherent.spanN] at *; omega))
    | (apply holds_eq <;> valnx hvv, hw, hpA
       all_goals first | rfl | omega)

end loop3

end FormalRV.Audit.Gidney2025.OnePrimeFramed
