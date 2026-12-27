import FormalRV.Audit.AliceBob.Semantic.OnePrime.ReqCall2
import FormalRV.Audit.AliceBob.Semantic.OnePrime.Loop4Call
import FormalRV.QParamSpec.Congr.DefEnvHoldsCongr

/-!
# Call `requires` of the fourth loop, with the residue one qubit shorter

The row of `gLoop4` requires `ell + 1 ≤ W4*w4`, and the `abOnePrime` unit states `ell ≤ W4*w4`. This
module derives the fourth loop's `requires` from the unit's at the call context in which `ell` is bound
to `ell - 1` (`req4`): the call values are `w4v' v` (`Loop4Call`), Gidney2025's `w4v v` with `ell` one
smaller, and the call context is `ctx4Low c v`, Gidney2025's `ctx4 c v` with that binding. It follows the
fourth loop's part of Gidney2025's `OnePrimeCallReq2` (`req4` there, at `w4v v` and `ctx4 c v`).

At that context the row's clause `ell + 1 ≤ W4*w4` reads `(ell - 1) + 1 ≤ W4*w4`, which holds since
`2 ≤ ell ≤ W4*w4`, and its clause `resBase + 3*(ell+2) ≤ addrBase` is weaker than the unit's. No other
layout clause of the row reads `ell`.

The row's table law does not read `ell` either, but Gidney2025's transport `Subst.transport` asks that
no `define` of the program reads a rebound name outside its parameters, and four defines of
`Gidney2025.prog` read `ell` (`cWidthPrimes`, `toffOnePrime`, `measOnePrime` and `cliffOnePrime`;
`gDefs_reads_ell`). The law reaches twelve defines (`lawNames`, `law4_calls`, `lawDefs_closed`), none of
which reads `ell`, `tOff` or `cb` outside its parameters (`lawDefs_envOK`). The law is therefore moved
to those defines alone (`lawDefs`, by `DefCongr.holds_defEnv_congr`), transported there, and moved back
(`law4`). The unit's clause it comes from is clause 53 of the unit's `requires` (`abrow_law4`), as in
`gOnePrime`'s.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.AliceBob.Semantic.OnePrime

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open ResourceProof (gDefs gL4Req)
open Subst

/-! ### The defines the table law reaches -/

/-- the defines the fourth loop's table law calls, directly or through another -/
def lawNames : List String :=
  ["lookupVal", "lookup4Val", "bit", "anfFold", "bitXor", "isSubmask", "contribOf", "resProd",
    "pAt", "modInv", "powMod", "Mtrunc"]

/-- those defines alone, as `Gidney2025.prog` states them -/
def lawDefs : DefEnv := gDefs.filter (fun p ↦ lawNames.contains p.1)

theorem lawDefs_agree : DefAgreeOn gDefs lawDefs lawNames := by
  intro nm hn
  simp only [lawNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lawDefs_closed : DefClosedOn gDefs lawNames := by
  intro nm hn
  simp only [lawNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    intro d hd
    change some _ = some d at hd
    cases Option.some.inj hd
    simp [lawNames, SExpr.appsOf]

/-- none of those defines reads `tOff`, `cb` or `ell` outside its parameters -/
theorem lawDefs_envOK : envOK lawDefs ["tOff", "cb", "ell"] = true := by decide

/-- the program's defines do read `ell` outside their parameters -/
theorem gDefs_reads_ell : envOK gDefs ["ell"] = false := by decide

/-- the fourth loop's table law calls only those defines -/
theorem law4_calls : ∀ name ∈ SProp'.appsOf (conj 0 gL4Req.requires), name ∈ lawNames := by
  simp [ResourceProof.gL4Req, conj, SProp'.appsOf, SExpr.appsOf, lawNames]

/-- the unit's clause 53 calls only those defines -/
theorem abrow_law4_calls : ∀ name ∈ SProp'.appsOf (conj 53 abrow.requires), name ∈ lawNames := by
  simp [abrow, conj, SProp'.appsOf, SExpr.appsOf, lawNames]

/-- the unit's clause 53 is the fourth loop's table law at the call's table offset -/
theorem abrow_law4 :
    sbP [("tOff", offE "offL4")] (conj 0 gL4Req.requires) = conj 53 abrow.requires := rfl

/-! ### The call context -/

/-- the fourth loop's call context with `ell` bound to `ell - 1` -/
def ctx4Low (c : Ctx) (v : String → Nat) : Ctx :=
  (ctx4 c v).withVar "ell" ((v "ell" - 1 : Nat) : ℂ)

/-- the call context carries the call values with `ell` one smaller -/
theorem ctx4Low_values (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) :
    ∀ s, (ctx4Low c v).lookupVar s = (w4v' v s : ℂ) :=
  w4v'_ctx (ctx4 c v) v (ctx4_values c v hv)

theorem w4v'_cb (v : String → Nat) : w4v' v "cb" = cb4 v := rfl
theorem w4v'_tOff (v : String → Nat) :
    w4v' v "tOff" = v "i" * v "primeStride" + v "offL4" := rfl

theorem w4v'_ne (v : String → Nat) (s : String) (h : s ∉ ["tOff", "cb", "ell"]) :
    w4v' v s = v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [w4v'_of_ne v s h.2.2, w4v_ne v s (by simp [h.1, h.2.1])]

/-- the fourth loop's fuel does not read `ell` -/
theorem w4v'_fuel (F : Nat) (v : String → Nat) :
    HoareLoop4StepCells.fuel F (w4v' v) = HoareLoop4StepCells.fuel F (w4v v) := rfl

/-! ### The fourth loop -/

/-- the fourth loop's table law at the call context with `ell` bound to `ell - 1` -/
theorem law4 (FL : Nat) (c : Ctx) (v : String → Nat) (hv : ∀ s, c.lookupVar s = (v s : ℂ))
    (hr : SProp'.holds gDefs FL c abrow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs FL (ampC (ctx4Low c v) α) (conj 0 gL4Req.requires) := by
  set c4 := ampC (ctx4Low c v) α with hc4
  have hw : ∀ s, c4.lookupVar s = (w4v' v s : ℂ) := ctx4Low_values c v hv
  have hsrc : SProp'.holds lawDefs FL c
      (sbP [("tOff", offE "offL4")] (conj 0 gL4Req.requires)) := by
    rw [abrow_law4]
    exact (holds_defEnv_congr gDefs lawDefs lawNames lawDefs_agree lawDefs_closed FL _
      abrow_law4_calls c).mp (holds_conj _ _ _ 53 _ hr)
  refine (holds_defEnv_congr gDefs lawDefs lawNames lawDefs_agree lawDefs_closed FL _
    law4_calls c4).mpr ?_
  refine transport lawDefs ["tOff", "cb", "ell"]
    ["tOff", "cb", "ell", "i", "primeStride", "offL4"]
    [("tOff", offE "offL4")] FL v (w4v' v) lawDefs_envOK (by decide)
    (lookup_keys _ _ (by decide)) ?_ _ (by decide) c4 c ?_ (fun s _ _ => hv s) ?_ hsrc
  · intro c2 h2 x t hx
    obtain ⟨rfl, rfl⟩ : x = "tOff" ∧ t = offE "offL4" := by simpa using! lookup_some _ _ _ hx
    exact offE_value _ _ _ _ _ (h2 _ (by decide) (by decide)) (h2 _ (by decide) (by decide))
      (h2 _ (by decide) (by decide))
  · exact Ag.of_values _ _ _ _ _ hw hv (fun s hs => w4v'_ne v s hs) rfl rfl
  · intro s _; exact hw s

/-- the fourth loop's `requires` at its call context with `ell` bound to `ell - 1` -/
theorem req4 (FL : Nat) (hFL : 2 ≤ FL) (c : Ctx) (v : String → Nat)
    (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (N : ABNum v)
    (hr : SProp'.holds gDefs FL c abrow.requires) (α : ℕ → ℂ) :
    SProp'.holds gDefs FL (ampC (ctx4Low c v) α) gL4Req.requires := by
  set c4 := ampC (ctx4Low c v) α with hc4
  have hw : ∀ s, c4.lookupVar s = (w4v' v s : ℂ) := ctx4Low_values c v hv
  have hvv : ∀ s, s ∉ ["tOff", "cb", "ell"] → c4.lookupVar s = (v s : ℂ) := fun s hs => by
    rw [hw, w4v'_ne v s hs]
  have hlaw : SProp'.holds gDefs FL c4 (conj 0 gL4Req.requires) := law4 FL c v hv hr α
  have ht := op_trunc FL hFL c v hv hr
  have hm := mtrunc_at FL hFL c v hv c4 (hvv "modN" (by decide)) (hvv "shT" (by decide))
  have g := N.geo
  have := N.w4two; have := N.f1; have := N.ellW4_low; have := N.ell2; have := N.trunc_f
  have := N.addr_pp4; have := N.pp_top4; have := N.res_pad
  have := g.acc_res; have := g.res_help; have := g.help_addr; have := g.top_dim; have := g.top_cb
  have := g.rb_top; have := g.recTop_dim
  have hb := one_prime_band v g; have hrb := rb_ge' v g
  have hc := cb6_end v
  have : cb4 v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb" + pW v := by
    unfold pW cb4 cb3 cb2; omega
  have hW4 : 1 ≤ v "W4" := N.W4pos
  have : v "cb" ≤ cb4 v := by unfold cb4 cb3 cb2; omega
  have : v "w4" < 2 ^ v "w4" := Nat.lt_two_pow_self
  have : v "w4" / 2 < 2 ^ (v "w4" / 2) := Nat.lt_two_pow_self
  have : v "w4" - v "w4" / 2 < 2 ^ (v "w4" - v "w4" / 2) := Nat.lt_two_pow_self
  have hc4c := w4v'_cb v
  have hc4e := w4v'_ell v
  have hM : SProp'.holds gDefs FL c4
      (.cmp .le (.app "Mtrunc" [.var "modN", .var "shT"]) (.var "trunc")) := by
    exact holds_le _ _ _ _ _ _ _ hm (valN_var gDefs FL c4 "trunc" _ (hvv "trunc" (by decide))) ht
  unfold ResourceProof.gL4Req
  simp only [SProp'.holds]
  refine ⟨hlaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact hM
    | (apply holds_le <;> valn hvv, hw
       all_goals first
         | omega
         | (simp only [hc4c, hc4e, HoareUnloop3RecordSource.fourthWidth] at *; omega))
    | (apply holds_eq <;> valn hvv, hw
       all_goals rfl)

#verify_clean law4
#verify_clean req4

end FormalRV.Audit.AliceBob.Semantic.OnePrime
