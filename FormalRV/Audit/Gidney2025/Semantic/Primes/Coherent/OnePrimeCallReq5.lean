import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeCallReq3

/-!
# Call `requires` of the reverse third loop at every reading

This module derives the reverse third loop's `requires` at its call context `ctx5` and at every reading from
the unit's `requires` (`req5`). One clause subtracts past zero at `W3a = 2`, so it is read over `ℤ` through
the integer-value lemmas `valZ_sub` and `holds_leZ`.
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
open HoareLoop4LawNumeric (bindValues bind_values)
open HoareUnloop3Coherent (draftTop)
open Subst

/-! ### Integer values -/

theorem valZ_of_nat {de : DefEnv} {F : Nat} {c : Ctx} {e : SExpr} {n : Nat}
    (h : SExpr.evalF de F c e = ((n : ℕ) : ℂ)) : SExpr.evalF de F c e = (((n : ℤ)) : ℂ) := by
  rw [h]; push_cast; rfl

theorem valZ_add (de : DefEnv) (F : Nat) (c : Ctx) (a b : SExpr) (x y : ℤ)
    (ha : SExpr.evalF de F c a = (x : ℂ)) (hb : SExpr.evalF de F c b = (y : ℂ)) :
    SExpr.evalF de F c (.add a b) = ((x + y : ℤ) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem valZ_sub (de : DefEnv) (F : Nat) (c : Ctx) (a b : SExpr) (x y : ℤ)
    (ha : SExpr.evalF de F c a = (x : ℂ)) (hb : SExpr.evalF de F c b = (y : ℂ)) :
    SExpr.evalF de F c (.sub a b) = ((x - y : ℤ) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem valZ_mul (de : DefEnv) (F : Nat) (c : Ctx) (a b : SExpr) (x y : ℤ)
    (ha : SExpr.evalF de F c a = (x : ℂ)) (hb : SExpr.evalF de F c b = (y : ℂ)) :
    SExpr.evalF de F c (.mul a b) = ((x * y : ℤ) : ℂ) := by
  simp only [SExpr.evalF, ha, hb]; push_cast; ring

theorem holds_leZ (de : DefEnv) (F : Nat) (c : Ctx) (l r : SExpr) (a b : ℤ)
    (hl : SExpr.evalF de F c l = (a : ℂ)) (hr : SExpr.evalF de F c r = (b : ℂ)) (hab : a ≤ b) :
    SProp'.holds de F c (.cmp .le l r) := by
  simp only [SProp'.holds, hl, hr, toI_intCast]; exact hab

/-- the integer value tree of a clause: sums, differences and products over `ℤ`, every other
node a natural value -/
macro "valz " hv:term "," hw:term : tactic => `(tactic| repeat' (first
  | apply valZ_add
  | apply valZ_sub
  | apply valZ_mul
  | (apply valZ_of_nat; valn $hv, $hw)))

/-! ### The call context -/

theorem w5v_ne (TB : Tables) (v : String → Nat) (s : String)
    (h : s ∉ ["modulus", "tOff", "ventC", "ventA", "recBase", "cb"]) : w5v TB v s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold w5v
  split <;> simp_all

/-- the reverse third loop's call context -/
def ctx5 (TB : Tables) (c : Ctx) (v : String → Nat) : Ctx :=
  (((((c.withVar "modulus" (w5v TB v "modulus" : ℂ)).withVar "tOff" (w5v TB v "tOff" : ℂ)).withVar
    "ventC" (w5v TB v "ventC" : ℂ)).withVar "ventA" (w5v TB v "ventA" : ℂ)).withVar
    "recBase" (w5v TB v "recBase" : ℂ)).withVar "cb" (w5v TB v "cb" : ℂ)

theorem ctx5_values (TB : Tables) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (ctx5 TB c v).lookupVar s = (w5v TB v s : ℂ) := by
  intro s
  unfold ctx5
  rw [lookupVar_withVar, lookupVar_withVar, lookupVar_withVar, lookupVar_withVar,
    lookupVar_withVar, lookupVar_withVar, hv]
  by_cases h1 : "cb" = s
  · subst h1; rfl
  · by_cases h2 : "recBase" = s
    · subst h2; rfl
    · by_cases h3 : "ventA" = s
      · subst h3; rfl
      · by_cases h4 : "ventC" = s
        · subst h4; rfl
        · by_cases h5 : "tOff" = s
          · subst h5; rfl
          · by_cases h6 : "modulus" = s
            · subst h6; rfl
            · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
                w5v_ne TB v s (by simp; exact ⟨Ne.symm h6, Ne.symm h5, Ne.symm h4, Ne.symm h3,
                  Ne.symm h2, Ne.symm h1⟩)]

section unloop3
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : OPNum v)
  (hr : SProp'.holds gDefs FL c oprow.requires) (m : Nat) (α : ℕ → ℂ)
include hFL hv hT N hr

/-- the reverse third loop's `requires` at its call context, at every reading -/
theorem req5 : SProp'.holds HoareUnloop3Coherent.l3Defs FL
    (ampC ((ctx5 TB c v).withVar "rec" (m : ℂ)) α) draftTop.requires := by
  show SProp'.holds gDefs FL _ draftTop.requires
  set c5 := ampC ((ctx5 TB c v).withVar "rec" (m : ℂ)) α with hc5
  have hw : ∀ s, c5.lookupVar s = (bindValues (w5v TB v) "rec" m s : ℂ) :=
    bind_values _ _ (ctx5_values TB c v hv) "rec" m
  have hne (s : String)
      (hs : s ∉ ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]) :
      bindValues (w5v TB v) "rec" m s = v s := by
    have h' : s ≠ "rec" := fun e => hs (by simp [e])
    simp only [bindValues, if_neg h']
    exact w5v_ne TB v s (fun hm => hs (by simp at hm ⊢; tauto))
  have hvv : ∀ s, s ∉ ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"] →
      c5.lookupVar s = (v s : ℂ) := fun s hs => by rw [hw, hne s hs]
  have hpA : SExpr.evalF gDefs FL c5 (.app "pAt" [.var "i"]) = ((TB.pr (v "i") : Nat) : ℂ) :=
    pAt_at c TB v hv FL hFL c5 (hvv "i" (by decide)) hT
  have hlaw (n k : Nat) (hm : sbP [("tOff", offE "offL3b"), ("ventC", offE "offL3c"),
      ("modulus", .app "pAt" [.var "i"])] (conj n draftTop.requires) = conj k oprow.requires)
      (hok : okP gDefs ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]
        ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec", "i", "primeStride",
          "offL3b", "offL3c"]
        [("tOff", offE "offL3b"), ("ventC", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
        (conj n draftTop.requires) = true) :
      SProp'.holds gDefs FL c5 (conj n draftTop.requires) := by
    refine transportA gDefs ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec"]
      ["modulus", "tOff", "ventC", "ventA", "recBase", "cb", "rec", "i", "primeStride",
        "offL3b", "offL3c"]
      [("tOff", offE "offL3b"), ("ventC", offE "offL3c"), ("modulus", .app "pAt" [.var "i"])]
      FL v (bindValues (w5v TB v) "rec" m) (by decide) (by decide)
      (lookup_keys _ _ (by decide)) _ hok c5 c ?_ ?_ (fun s _ _ => hv s) ?_ ?_
    · intro c2 ha2 h2 x t hx
      have hmem := lookup_some _ _ _ hx
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide))
          (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      · exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide))
          (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      · exact pAt_at c TB v hv FL hFL c2 (h2 _ (by decide) (by decide))
          (at_of_arrs hT ha2)
    · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => hne s hs) rfl rfl
    · intro s _; exact hw s
    · rw [hm]; exact holds_conj _ _ _ k _ hr
  have hl22 := hlaw 22 27 rfl (by decide)
  have hl23 := hlaw 23 51 rfl (by decide)
  have hl24 := hlaw 24 54 rfl (by decide)
  have hl25 := hlaw 25 55 rfl (by decide)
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
  have : v "cb" ≤ cb5 v := by unfold cb5 cb4 cb3 cb2; omega
  have : cb5 v + u3W v ≤ v "cb" + pW v := by unfold pW cb5 cb4 cb3 cb2; omega
  have : 2 * v "w3" < 2 ^ (2 * v "w3") := Nat.lt_two_pow_self
  have : v "w3" < 2 ^ v "w3" := Nat.lt_two_pow_self
  have : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have : v "w4" / 2 < 2 ^ (v "w4" / 2) := Nat.lt_two_pow_self
  have : v "w4" - v "w4" / 2 < 2 ^ (v "w4" - v "w4" / 2) := Nat.lt_two_pow_self
  have hrs : rs v = (v "W3a" - 2) * v "W3b" + 2 := rfl
  have e1 : bindValues (w5v TB v) "rec" m "cb" = cb5 v := rfl
  have e2 : bindValues (w5v TB v) "rec" m "recBase" = rb v := rfl
  have e3 : bindValues (w5v TB v) "rec" m "modulus" = TB.pr (v "i") := rfl
  have h5 : cb5 v = v "cb" + v "W1" * HoareLoop1LookupContract.recordStride v + l2W v + l3W v +
      l4W v := by unfold cb5 cb4 cb3 cb2; omega
  -- the clause read over `ℤ`
  have hZ : SProp'.holds gDefs FL c5 (conj 17 draftTop.requires) := by
    have hN : v "top" + (v "W3a" - 2) * (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" +
        3 * v "ell") + v "ell" + 1) + 2 * v "ell" + 2 + l4W v ≤
        cb5 v + (v "W3b" * (2 ^ (2 * v "w3") - 2 * v "w3" + 3 * v "ell") + v "ell" + 1) := by
      rw [h5]; unfold l3W; omega
    unfold l4W at hN
    have s1 : 2 ≤ v "W3a" := N.W3a2
    have s2 : 2 * v "w3" ≤ 2 ^ (2 * v "w3") := by omega
    have s3 : v "w4" ≤ 2 ^ v "w4" := by omega
    have s4 : v "w4" ≤ 2 * (2 ^ v "w4" - v "w4") + 5 * v "f" + 2 ^ (v "w4" / 2) +
        2 ^ (v "w4" - v "w4" / 2) := by omega
    zify [s1, s2, s3, s4] at hN
    unfold HoareUnloop3Coherent.draftTop
    simp only [conj]
    apply holds_leZ <;> valz hvv, hw
    all_goals first
      | (simp only [e1]; push_cast at hN ⊢; linarith only [hN])
      | omega
  unfold HoareUnloop3Coherent.draftTop at hZ hl22 hl23 hl24 hl25 ⊢
  simp only [conj] at hZ hl22 hl23 hl24 hl25
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hZ, ?_, ?_, ?_,
    ?_, hl22, hl23, hl24, hl25, ?_⟩
  all_goals first
    | (apply holds_le <;> valnx hvv, hw, hpA
       all_goals first | omega | (simp only [e1, e2, e3, l3W, l4W, u3W] at *; omega))
    | (apply holds_lt <;> valnx hvv, hw, hpA
       all_goals first | omega | (simp only [e1, e2, e3] at *; omega))
    | (apply holds_eq <;> valnx hvv, hw, hpA
       all_goals first | rfl | omega)

end unloop3

end FormalRV.Audit.Gidney2025.OnePrimeFramed
