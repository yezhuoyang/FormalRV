import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Requires.OnePrimeCallReq
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionBounds

/-!
# Call `requires` of the second loop, its reversal and the fourth loop

This module derives the `requires` of the second loop, its reversal and the fourth loop at their call
contexts (`ctx2`, `ctx4`) from the unit's `requires`: `req2` for the second loop, `req6` for the reverse
second loop and `req4` for the fourth loop, with the truncation facts they need (`mtrunc_at`, `op_trunc`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.CtxCongr (lookupVar_withVar)
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gL4Req)
open HoareDlogTables (Tables)
open HoareLoop4LawNumeric (bind_values)
open HoareContributionBounds (mtrunc_app_value)
open Subst

theorem ampC_values (c : Ctx) (α : ℕ → ℂ) (s : String) :
    (ampC c α).lookupVar s = c.lookupVar s := rfl

section unit
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs FL c oprow.requires)
include hFL hv hr

include hT in
/-- the unit's prime: at least two, its order below `2^cl`, itself at most `2^ell` -/
theorem op_p : 2 ≤ TB.pr (v "i") ∧ TB.pr (v "i") - 1 < 2 ^ v "cl" ∧
    TB.pr (v "i") ≤ 2 ^ v "ell" := by
  have hpa := pAt_at c TB v hv FL hFL c (hv "i") hT
  have h2 : 2 ≤ TB.pr (v "i") :=
    le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) hpa (holds_conj _ _ _ 0 _ hr)
  refine ⟨h2, ?_, ?_⟩
  · exact lt_of_holds _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpa (evalF_lit_any _ _ _ _) (by omega))
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "cl")))
      (holds_conj _ _ _ 1 _ hr)
  · exact le_of_holds _ _ _ _ _ _ _ hpa
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ (hv "ell")))
      (holds_conj _ _ _ 2 _ hr)

omit hr in
theorem mtrunc_at (c' : Ctx) (hn : c'.lookupVar "modN" = (v "modN" : ℂ))
    (hs : c'.lookupVar "shT" = (v "shT" : ℂ)) :
    SExpr.evalF gDefs FL c' (.app "Mtrunc" [.var "modN", .var "shT"]) =
      ((v "modN" / 2 ^ v "shT" : Nat) : ℂ) := by
  obtain ⟨G, rfl⟩ : ∃ G, FL = G + 1 := ⟨FL - 1, by omega⟩
  exact mtrunc_app_value G c' _ _ _ _ (valN_var _ _ _ _ _ hn) (valN_var _ _ _ _ _ hs)

/-- the unit's truncated modulus is positive: the row's last clause `1 ≤ Mtrunc(modN, shT)` -/
theorem op_mpos : 1 ≤ v "modN" / 2 ^ v "shT" :=
  le_of_holds _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 1) (mtrunc_at FL hFL c v hv c (hv "modN") (hv "shT"))
    (holds_conj _ _ _ 56 _ hr)

/-- the unit's accumulator modulus is at least the truncated modulus: the row's clause
`Mtrunc(modN, shT) ≤ trunc` -/
theorem op_trunc : v "modN" / 2 ^ v "shT" ≤ v "trunc" :=
  le_of_holds _ _ _ _ _ _ _ (mtrunc_at FL hFL c v hv c (hv "modN") (hv "shT"))
    (valN_var _ _ _ _ _ (hv "trunc")) (holds_conj _ _ _ 25 _ hr)

/-- the unit's accumulator modulus is positive -/
theorem op_trunc_pos : 0 < v "trunc" :=
  lt_of_lt_of_le (op_mpos FL hFL c v hv hr) (op_trunc FL hFL c v hv hr)

end unit

/-! ### The second loop and its reversal -/

/-- the call values of the second loop (`cb` its band) -/
def w2v (TB : Tables) (v : String → Nat) (cb : Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update v "modulus" (TB.pr (v "i") - 1)) "cb" cb

/-- the second loop's call context -/
def ctx2 (TB : Tables) (c : Ctx) (v : String → Nat) (cb : Nat) : Ctx :=
  (c.withVar "modulus" ((TB.pr (v "i") - 1 : Nat) : ℂ)).withVar "cb" (cb : ℂ)

theorem ctx2_values (TB : Tables) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (cb : Nat) : ∀ s, (ctx2 TB c v cb).lookupVar s = (w2v TB v cb s : ℂ) :=
  bind_values _ _ (bind_values c v hv "modulus" _) "cb" cb

theorem w2v_ne (TB : Tables) (v : String → Nat) (cb : Nat) (s : String) (h : s ∉ ["modulus", "cb"]) :
    w2v TB v cb s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [w2v, Symbolic.Env.update, ite_eq_right h.1, ite_eq_right h.2]

theorem w2v_md (TB : Tables) (v : String → Nat) (cb : Nat) : w2v TB v cb "modulus" = TB.pr (v "i") - 1 := rfl
theorem w2v_cb (TB : Tables) (v : String → Nat) (cb : Nat) : w2v TB v cb "cb" = cb := rfl

theorem ctx2_Values (TB : Tables) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (cb : Nat) : HoareLoop2Coherent.Values (ctx2 TB c v cb) (v "dim") (v "D") (v "cl")
      (TB.pr (v "i") - 1) (v "dlogBase") cb := by
  have h := ctx2_values TB c v hv cb
  exact ⟨h "dim", h "D", h "cl", h "modulus", h "dlogBase", h "cb"⟩

theorem ctx6_Values (TB : Tables) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (cb : Nat) : HoareUnloop2Coherent.Values (ctx2 TB c v cb) (v "dim") (v "D") (v "cl")
      (TB.pr (v "i") - 1) (v "dlogBase") cb := by
  have h := ctx2_values TB c v hv cb
  exact ⟨h "dim", h "D", h "cl", h "modulus", h "dlogBase", h "cb"⟩

section loop2
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (TB : Tables) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : TB.At c) (N : OPNum v)
  (hr : SProp'.holds gDefs FL c oprow.requires) (α : ℕ → ℂ)
include hFL hv hT N hr

/-- the second loop's `requires` at its call context -/
theorem req2 : SProp'.holds gDefs FL (ampC (ctx2 TB c v (cb2 v)) α)
    HoareLoop2Coherent.loopRow.requires := by
  have hw : ∀ s, (ampC (ctx2 TB c v (cb2 v)) α).lookupVar s = (w2v TB v (cb2 v) s : ℂ) :=
    ctx2_values TB c v hv _
  have hvv : ∀ s, s ∉ ["modulus", "cb"] →
      (ampC (ctx2 TB c v (cb2 v)) α).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w2v_ne TB v _ s hs]
  obtain ⟨hp, hpc, -⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := g.cl2; have := g.clD; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have h3 : cb2 v + l2W v = cb3 v := rfl
  have : cb3 v ≤ cb6 v := by unfold cb6 cb5 cb4; omega
  have : v "cb" ≤ cb2 v := by unfold cb2; omega
  unfold HoareLoop2Coherent.loopRow
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply holds_le <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, w2v_cb, l2W] at *; omega))
    | (apply holds_lt <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, w2v_cb, l2W] at *; omega))

/-- the reverse second loop's `requires` at its call context -/
theorem req6 : SProp'.holds gDefs FL (ampC (ctx2 TB c v (cb6 v)) α)
    HoareUnloop2Coherent.loopRow.requires := by
  have hw : ∀ s, (ampC (ctx2 TB c v (cb6 v)) α).lookupVar s = (w2v TB v (cb6 v) s : ℂ) :=
    ctx2_values TB c v hv _
  have hvv : ∀ s, s ∉ ["modulus", "cb"] →
      (ampC (ctx2 TB c v (cb6 v)) α).lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w2v_ne TB v _ s hs]
  obtain ⟨hp, hpc, -⟩ := op_p FL hFL c TB v hv hT hr
  have g := N.geo
  have := g.cl2; have := g.clD; have := g.dlog_acc; have := g.acc_res; have := g.res_help
  have := g.help_addr; have := g.addr_top; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have : v "cb" ≤ cb6 v := by unfold cb6 cb5 cb4 cb3 cb2; omega
  unfold HoareUnloop2Coherent.loopRow
  simp only [SProp'.holds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (apply holds_le <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, w2v_cb, l2W] at *; omega))
    | (apply holds_lt <;> valn hvv, hw
       all_goals first | omega | (simp only [w2v_md, w2v_cb, l2W] at *; omega))

end loop2

/-! ### The fourth loop -/

/-- the fourth loop's call context -/
def ctx4 (c : Ctx) (v : String → Nat) : Ctx :=
  (c.withVar "tOff" (w4v v "tOff" : ℂ)).withVar "cb" (cb4 v : ℂ)

theorem w4v_ne (v : String → Nat) (s : String) (h : s ∉ ["tOff", "cb"]) : w4v v s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold w4v
  split <;> simp_all

theorem ctx4_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (ctx4 c v).lookupVar s = (w4v v s : ℂ) := by
  intro s
  unfold ctx4
  rw [lookupVar_withVar, lookupVar_withVar, hv]
  by_cases h1 : "cb" = s
  · subst h1; rfl
  · by_cases h2 : "tOff" = s
    · subst h2; rfl
    · rw [ite_eq_right h1, ite_eq_right h2, w4v_ne v s (by simp; exact ⟨Ne.symm h2, Ne.symm h1⟩)]

section loop4
variable (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (N : OPNum v)
  (hr : SProp'.holds gDefs FL c oprow.requires) (α : ℕ → ℂ)
include hFL hv N hr

/-- the fourth loop's `requires` at its call context -/
theorem req4 : SProp'.holds gDefs FL (ampC (ctx4 c v) α) gL4Req.requires := by
  set c4 := ampC (ctx4 c v) α with hc4
  have hw : ∀ s, c4.lookupVar s = (w4v v s : ℂ) := ctx4_values c v hv
  have hvv : ∀ s, s ∉ ["tOff", "cb"] → c4.lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w4v_ne v s hs]
  have hlaw : SProp'.holds gDefs FL c4 (conj 0 gL4Req.requires) := by
    refine transport gDefs ["tOff", "cb"] ["tOff", "cb", "i", "primeStride", "offL4"]
      [("tOff", offE "offL4")] FL v (w4v v) (by decide) (by decide)
      (lookup_keys _ _ (by decide)) ?_ _ (by decide) c4 c ?_ (fun s _ _ => hv s) ?_ ?_
    · intro c2 h2 x t hx
      obtain ⟨rfl, rfl⟩ : x = "tOff" ∧ t = offE "offL4" := by simpa using! lookup_some _ _ _ hx
      exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
        (h2 _ (by decide) (by decide))
    · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => w4v_ne v s hs) rfl rfl
    · intro s _; exact hw s
    · exact holds_conj _ _ _ 53 _ hr
  have ht := op_trunc FL hFL c v hv hr
  have hm := mtrunc_at FL hFL c v hv c4 (hvv "modN" (by decide)) (hvv "shT" (by decide))
  have g := N.geo
  have := N.w4two; have := N.f1; have := N.ellW4; have := N.trunc_f; have := N.addr_pp4
  have := N.pp_top4; have := N.res_pad
  have := g.acc_res; have := g.res_help; have := g.help_addr; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have : cb4 v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" + pW v := by unfold pW cb4 cb3 cb2; omega
  have hW4 : 1 ≤ v "W4" := by
    have e := N.ellW4
    rcases Nat.eq_zero_or_pos (v "W4") with h | h
    · rw [h] at e; simp at e
    · exact h
  have : v "cb" ≤ cb4 v := by unfold cb4 cb3 cb2; omega
  have : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have : v "w4" / 2 < 2 ^ (v "w4" / 2) := Nat.lt_two_pow_self
  have : v "w4" - v "w4" / 2 < 2 ^ (v "w4" - v "w4" / 2) := Nat.lt_two_pow_self
  have hc4c : w4v v "cb" = cb4 v := rfl
  have hc4t : w4v v "tOff" = v "i" * v "primeStride" + v "offL4" := rfl
  have hM : SProp'.holds gDefs FL c4
      (.cmp .le (.app "Mtrunc" [.var "modN", .var "shT"]) (.var "trunc")) := by
    exact holds_le _ _ _ _ _ _ _ hm (valN_var gDefs FL c4 "trunc" _ (hvv "trunc" (by decide))) ht
  unfold ResourceProof.gL4Req
  simp only [SProp'.holds]
  refine ⟨hlaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact hM
    | (apply holds_le <;> valn hvv, hw
       all_goals first | omega | (simp only [hc4c, HoareUnloop3RecordSource.fourthWidth] at *; omega))
    | (apply holds_lt <;> valn hvv, hw
       all_goals omega)
    | (apply holds_eq <;> valn hvv, hw
       all_goals first | rfl | omega)

end loop4

end FormalRV.Audit.Gidney2025.OnePrimeFramed
