import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareL3PairSpecRd
import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.HoareUnloop3RoundReq
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.State.HoareLoop3Power

/-!
# Coherent pair's round defines at the l3Defs table

This module evaluates the coherent pair's round defines at the `l3Defs` table. `l3Old(u, …)` is the forward
residue after `u` rounds, `g^(dlog mod 2^((u+2)·w)) mod p` (the production `l3Outer`/`l3Round` closed forms,
transported to the `l3Defs` table; `l3Old_app_value`); `l3Wrap` is the forward step's wrap bit
(`l3Wrap_app_value`); `l3ResW` is the named residue width; `l3RecPos` is a record position; and
`l3PhaseRound_value` evaluates the round's phase. The prime and generator are the context's tables (`T.At c`);
`1 < p` is the caller's.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoareDlogTables (Tables)
open HoareLoop3Values (lookup3c_app_value lookup3a_app_value)
open HoareLoop3Outer (outer_app_value)
open HoareLoop3Round (round_app_value)

/-! ### The production loop-3 defines at the `l3Defs` table -/

def l3Names : List String :=
  ["l3Outer", "l3Round", "lookup3aVal", "lookup3cVal", "pAt", "gpAt", "powMod", "bit"]

theorem l3n_agree : DefAgreeOn gDefs l3Defs l3Names := by
  intro nm hnm
  simp only [l3Names, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem l3n_closed : DefClosedOn gDefs l3Names := by
  intro nm hnm d hd
  simp only [l3Names, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (conv at hd => lhs; whnf) <;> cases hd <;> simp [SExpr.appsOf, l3Names]

theorem evalF_l3n (fl : Nat) (c : Ctx) (e : SExpr) (he : ∀ x ∈ SExpr.appsOf e, x ∈ l3Names) :
    SExpr.evalF l3Defs fl c e = SExpr.evalF gDefs fl c e :=
  (evalF_defEnv_congr gDefs l3Defs l3Names l3n_agree l3n_closed fl e he c).symm

/-! ### `l3Old` -/

theorem old_body : l3Defs.find? (fun p ↦ p.1 == "l3Old") =
    some ("l3Old", ⟨["u", "wW", "WB", "i", "dlog"], [],
      .app "l3Outer" [.var "u", .var "wW", .var "WB", .var "i", .var "dlog",
        .app "lookup3cVal" [.var "i", (SExpr.var "dlog").mod
          ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))]]⟩) := rfl

/-- The forward residue after `u` rounds. -/
def oldN (T : Tables) (w i d u : Nat) : Nat := T.gr i ^ (d % 2 ^ ((u + 2) * w)) % T.pr i

/-- `l3Old(u, w, W3b, i, dlog)` at the `l3Defs` table. -/
theorem l3Old_app_value (u F : Nat) (c : Ctx) (U W B I D : SExpr) (w wb i d : Nat)
    (hU : SExpr.evalF l3Defs (F + 2 * u + wb + 9) c U = (u : ℂ))
    (hW : SExpr.evalF l3Defs (F + 2 * u + wb + 9) c W = (w : ℂ))
    (hB : SExpr.evalF l3Defs (F + 2 * u + wb + 9) c B = (wb : ℂ))
    (hI : SExpr.evalF l3Defs (F + 2 * u + wb + 9) c I = (i : ℂ))
    (hD : SExpr.evalF l3Defs (F + 2 * u + wb + 9) c D = (d : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) (hcap : T.pr i ≤ 2 ^ (wb * w)) :
    SExpr.evalF l3Defs (F + 2 * u + wb + 10) c (.app "l3Old" [U, W, B, I, D]) =
      ((oldN T w i d u : Nat) : ℂ) := by
  rw [show F + 2 * u + wb + 10 = (F + 2 * u + wb + 9) + 1 by omega,
    evalF_app_any l3Defs (F + 2 * u + wb + 9) c "l3Old" "l3Old" _ _ old_body]
  simp only [List.map_cons, List.map_nil, hU, hW, hB, hI, hD]
  let cc : Ctx := { c with vars := [("u", (u : ℂ)), ("wW", (w : ℂ)), ("WB", (wb : ℂ)),
    ("i", (i : ℂ)), ("dlog", (d : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs (F + 2 * u + wb + 9) cc _ = _
  rw [evalF_l3n _ _ _ (by simp [SExpr.appsOf, l3Names])]
  have vu (f : Nat) : SExpr.evalF gDefs f cc (.var "u") = (u : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vw (f : Nat) : SExpr.evalF gDefs f cc (.var "wW") = (w : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vb (f : Nat) : SExpr.evalF gDefs f cc (.var "WB") = (wb : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vd (f : Nat) : SExpr.evalF gDefs f cc (.var "dlog") = (d : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vlo (f : Nat) : SExpr.evalF gDefs f cc
      ((SExpr.var "dlog").mod ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))) =
      ((d % 2 ^ (2 * w) : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (vd f)
      (valN_pow _ _ _ _ _ 2 (2 * w) (evalF_lit_any _ _ _ _)
        (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (vw f))) (Nat.two_pow_pos _)
  have hinit := lookup3c_app_value (F + 2 * u + wb + 4) cc _ _ i (d % 2 ^ (2 * w)) (vi _)
    (vlo _) T hT hp1
  have hout := outer_app_value u (F + 3) cc (.var "u") (.var "wW") (.var "WB") (.var "i")
    (.var "dlog") (.app "lookup3cVal" [.var "i", (SExpr.var "dlog").mod
      ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))]) w wb i d T hT hp1
    (vu _) (vw _) (vb _) (vi _) (vd _) (by
      rw [show F + 3 + 2 * u + wb + 5 = F + 2 * u + wb + 8 by omega]
      exact hinit) hcap
  rw [show F + 3 + 2 * u + wb + 6 = F + 2 * u + wb + 9 by omega] at hout
  exact hout

/-- The same at any fuel above the recursion's depth. -/
theorem l3Old_value_ge (u G : Nat) (c : Ctx) (U W B I D : SExpr) (w wb i d : Nat)
    (hG : 2 * u + wb + 10 ≤ G)
    (hU : SExpr.evalF l3Defs (G - 1) c U = (u : ℂ))
    (hW : SExpr.evalF l3Defs (G - 1) c W = (w : ℂ))
    (hB : SExpr.evalF l3Defs (G - 1) c B = (wb : ℂ))
    (hI : SExpr.evalF l3Defs (G - 1) c I = (i : ℂ))
    (hD : SExpr.evalF l3Defs (G - 1) c D = (d : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) (hcap : T.pr i ≤ 2 ^ (wb * w)) :
    SExpr.evalF l3Defs G c (.app "l3Old" [U, W, B, I, D]) = ((oldN T w i d u : Nat) : ℂ) := by
  have e : G = (G - (2 * u + wb + 10)) + 2 * u + wb + 10 := by omega
  have e1 : G - 1 = (G - (2 * u + wb + 10)) + 2 * u + wb + 9 := by omega
  rw [e1] at hU hW hB hI hD
  rw [e]
  exact l3Old_app_value u _ c U W B I D w wb i d hU hW hB hI hD T hT hp1 hcap

/-! ### `l3Wrap` -/

theorem wrap_body : l3Defs.find? (fun p ↦ p.1 == "l3Wrap") =
    some ("l3Wrap", ⟨["k", "wW", "i", "j", "lHi", "res"], [],
      .iteCmp .lt (.app "l3Round" [.var "k", .var "wW", .var "i", .var "j", .var "lHi",
          .var "res"])
        (((SExpr.app "pAt" [.var "i"]).sub (.app "lookup3aVal" [.var "wW", .var "i", .var "j",
          .var "k", ((SExpr.var "lHi").mul ((SExpr.lit 2).pow (.var "wW"))).add
            (((SExpr.var "res").shr ((SExpr.var "k").mul (.var "wW"))).mod
              ((SExpr.lit 2).pow (.var "wW")))])).mod (.app "pAt" [.var "i"]))
        (.lit 1) (.lit 0)⟩) := rfl

/-- The forward step's wrap bit. -/
def wrapN (T : Tables) (w i j h r k : Nat) : Nat :=
  if (r % 2 ^ (k * w) * T.gr i ^ (h * 2 ^ (j * w))) % T.pr i <
      (T.pr i - HoareLoop3TableAgreement.contribution T w i j k (h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w)) % T.pr i then 1 else 0

theorem evalF_iteCmp_l3 (de : DefEnv) (f : Nat) (c : Ctx) (op : CmpOp) (l r a b : SExpr) :
    SExpr.evalF de f c (.iteCmp op l r a b) =
      if cmpHolds op (SExpr.evalF de f c l) (SExpr.evalF de f c r) then SExpr.evalF de f c a
      else SExpr.evalF de f c b := by
  cases f <;> simp only [SExpr.evalF]

/-- `l3Wrap(k, w, i, j, h, r)` at the `l3Defs` table. -/
theorem l3Wrap_app_value (k F : Nat) (c : Ctx) (K W I J H R : SExpr) (w i j h r : Nat)
    (hK : SExpr.evalF l3Defs (F + k + 6) c K = (k : ℂ))
    (hW : SExpr.evalF l3Defs (F + k + 6) c W = (w : ℂ))
    (hI : SExpr.evalF l3Defs (F + k + 6) c I = (i : ℂ))
    (hJ : SExpr.evalF l3Defs (F + k + 6) c J = (j : ℂ))
    (hH : SExpr.evalF l3Defs (F + k + 6) c H = (h : ℂ))
    (hR : SExpr.evalF l3Defs (F + k + 6) c R = (r : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF l3Defs (F + k + 7) c (.app "l3Wrap" [K, W, I, J, H, R]) =
      ((wrapN T w i j h r k : Nat) : ℂ) := by
  rw [show F + k + 7 = (F + k + 6) + 1 by omega,
    evalF_app_any l3Defs (F + k + 6) c "l3Wrap" "l3Wrap" _ _ wrap_body]
  simp only [List.map_cons, List.map_nil, hK, hW, hI, hJ, hH, hR]
  let cc : Ctx := { c with vars := [("k", (k : ℂ)), ("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("lHi", (h : ℂ)), ("res", (r : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs (F + k + 6) cc _ = _
  rw [evalF_l3n _ _ _ (by simp [SExpr.appsOf, l3Names]), evalF_iteCmp_l3]
  have v (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (f : Nat) :
      SExpr.evalF gDefs f cc (.var s) = (x : ℂ) := valN_var _ _ _ _ _ hs
  have vk := v "k" k (by simp [cc, Ctx.lookupVar])
  have vw := v "wW" w (by simp [cc, Ctx.lookupVar])
  have vi := v "i" i (by simp [cc, Ctx.lookupVar])
  have vj := v "j" j (by simp [cc, Ctx.lookupVar])
  have vh := v "lHi" h (by simp [cc, Ctx.lookupVar])
  have vr := v "res" r (by simp [cc, Ctx.lookupVar])
  have hp := hp1
  have hRd : SExpr.evalF gDefs (F + k + 6) cc (.app "l3Round" [.var "k", .var "wW", .var "i",
      .var "j", .var "lHi", .var "res"]) =
      (((r % 2 ^ (k * w)) * (T.gr i) ^ (h * 2 ^ (j * w))) % T.pr i : Nat) := by
    have := round_app_value k (F + 1) cc (.var "k") (.var "wW") (.var "i") (.var "j")
      (.var "lHi") (.var "res") w i j h r (vk _) (vw _) (vi _) (vj _) (vh _) (vr _) T hT hp1
    rwa [show F + 1 + k + 5 = F + k + 6 by omega] at this
  have hA (f : Nat) : SExpr.evalF gDefs f cc (((SExpr.var "lHi").mul
      ((SExpr.lit 2).pow (.var "wW"))).add (((SExpr.var "res").shr
        ((SExpr.var "k").mul (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW")))) =
      ((h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vh f)
      (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f)))
      (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (vr f)
        (evalF_mul_nat _ _ _ _ _ _ _ (vk f) (vw f)))
        (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw f)) (Nat.two_pow_pos _))
  have hL : SExpr.evalF gDefs (F + k + 6) cc (.app "lookup3aVal" [.var "wW", .var "i", .var "j",
      .var "k", ((SExpr.var "lHi").mul ((SExpr.lit 2).pow (.var "wW"))).add
        (((SExpr.var "res").shr ((SExpr.var "k").mul (.var "wW"))).mod
          ((SExpr.lit 2).pow (.var "wW")))]) =
      ((HoareLoop3TableAgreement.contribution T w i j k (h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w) : Nat) : ℂ) := by
    have := lookup3a_app_value (F + k + 2) cc _ _ _ _ _ w i j k _ (vw _) (vi _) (vj _) (vk _)
      (hA _) T hT hp1
    rwa [show F + k + 2 + 4 = F + k + 6 by omega] at this
  have hP : SExpr.evalF gDefs (F + k + 6) cc (.app "pAt" [.var "i"]) = ((T.pr i : Nat) : ℂ) := by
    have := pAt_app_value (F + k + 4) cc (.var "i") i (vi _) T.pr hT.1
    rwa [show F + k + 4 + 2 = F + k + 6 by omega] at this
  have hlt : HoareLoop3TableAgreement.contribution T w i j k (h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w) ≤ T.pr i :=
    (Nat.mod_lt _ (by omega)).le
  have hM : SExpr.evalF gDefs (F + k + 6) cc (((SExpr.app "pAt" [.var "i"]).sub
      (.app "lookup3aVal" [.var "wW", .var "i", .var "j", .var "k",
        ((SExpr.var "lHi").mul ((SExpr.lit 2).pow (.var "wW"))).add
          (((SExpr.var "res").shr ((SExpr.var "k").mul (.var "wW"))).mod
            ((SExpr.lit 2).pow (.var "wW")))])).mod (.app "pAt" [.var "i"])) =
      (((T.pr i - HoareLoop3TableAgreement.contribution T w i j k (h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w)) % T.pr i : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hP hL hlt) hP (by omega)
  rw [hRd, hM]
  unfold wrapN
  by_cases hc : (r % 2 ^ (k * w) * T.gr i ^ (h * 2 ^ (j * w))) % T.pr i <
      (T.pr i - HoareLoop3TableAgreement.contribution T w i j k (h * 2 ^ w + r / 2 ^ (k * w) % 2 ^ w)) % T.pr i
  · rw [if_pos hc, if_pos (by simp [cmpHolds]; exact_mod_cast hc)]
    exact evalF_lit_any _ _ _ 1
  · rw [if_neg hc, if_neg (by simp [cmpHolds]; exact_mod_cast (not_lt.mp hc))]
    exact evalF_lit_any _ _ _ 0

/-! ### `l3ResW` and `l3RecPos` -/

theorem resW_body : l3Defs.find? (fun p ↦ p.1 == "l3ResW") =
    some ("l3ResW", ⟨["WB", "wW", "lW"], [],
      .iteCmp .lt ((SExpr.var "WB").mul (.var "wW")) ((SExpr.var "lW").add (.lit 1))
        ((SExpr.var "lW").add (.lit 1)) ((SExpr.var "WB").mul (.var "wW"))⟩) := rfl

/-- The named residue width. -/
def resWN (b w e : Nat) : Nat := if b * w < e + 1 then e + 1 else b * w

theorem l3ResW_app_value (F : Nat) (c : Ctx) (B W E : SExpr) (b w e : Nat)
    (hB : SExpr.evalF l3Defs F c B = (b : ℂ)) (hW : SExpr.evalF l3Defs F c W = (w : ℂ))
    (hE : SExpr.evalF l3Defs F c E = (e : ℂ)) :
    SExpr.evalF l3Defs (F + 1) c (.app "l3ResW" [B, W, E]) = ((resWN b w e : Nat) : ℂ) := by
  rw [evalF_app_any l3Defs F c "l3ResW" "l3ResW" _ _ resW_body]
  simp only [List.map_cons, List.map_nil, hB, hW, hE]
  let cc : Ctx := { c with vars := [("WB", (b : ℂ)), ("wW", (w : ℂ)), ("lW", (e : ℂ))] ++
    c.vars }
  change SExpr.evalF l3Defs F cc _ = _
  have v (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) :
      SExpr.evalF l3Defs F cc (.var s) = (x : ℂ) := valN_var _ _ _ _ _ hs
  have vb := v "WB" b (by simp [cc, Ctx.lookupVar])
  have vw := v "wW" w (by simp [cc, Ctx.lookupVar])
  have ve := v "lW" e (by simp [cc, Ctx.lookupVar])
  have hbw := evalF_mul_nat l3Defs F cc _ _ _ _ vb vw
  have he1 := evalF_add_nat l3Defs F cc _ _ _ _ ve (evalF_lit_any _ _ _ 1)
  rw [evalF_iteCmp_l3, hbw, he1]
  unfold resWN
  by_cases hc : b * w < e + 1
  · rw [if_pos hc, if_pos (by simp [cmpHolds]; exact_mod_cast hc)]
  · rw [if_neg hc, if_neg (by simp [cmpHolds]; exact_mod_cast (not_lt.mp hc))]

theorem recPos_body : l3Defs.find? (fun p ↦ p.1 == "l3RecPos") =
    some ("l3RecPos", ⟨["t", "wW", "WA", "WB", "lW", "recB", "cbF"], [],
      .iteCmp .lt (.var "t") (((SExpr.var "WA").sub (.lit 2)).mul (.var "WB"))
        ((SExpr.var "recB").add (.var "t"))
        (((((((SExpr.var "cbF").add ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW")))).sub
          ((SExpr.lit 2).mul (.var "wW"))).sub (.lit 1)).add
          ((((SExpr.var "t").sub (((SExpr.var "WA").sub (.lit 2)).mul (.var "WB"))).fdiv
            ((SExpr.var "lW").add (.lit 1))).mul
            ((((SExpr.var "WB").mul ((((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))).sub
              ((SExpr.lit 2).mul (.var "wW"))).add ((SExpr.lit 3).mul (.var "lW")))).add
                (.var "lW")).add (.lit 1)))).add
          ((SExpr.var "WB").mul ((((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))).sub
            ((SExpr.lit 2).mul (.var "wW"))).add ((SExpr.lit 3).mul (.var "lW"))))).add
          (((SExpr.var "t").sub (((SExpr.var "WA").sub (.lit 2)).mul (.var "WB"))).mod
            ((SExpr.var "lW").add (.lit 1))))⟩) := rfl

#verify_clean l3n_agree
#verify_clean l3n_closed
#verify_clean l3Old_app_value
#verify_clean l3Old_value_ge
#verify_clean l3Wrap_app_value
#verify_clean l3ResW_app_value
#verify_clean recPos_body

/-- The record position of forward record `t`. -/
def recPosN (w A B E recB cbF t : Nat) : Nat :=
  if t < (A - 2) * B then recB + t else
    cbF + 2 ^ (2 * w) - 2 * w - 1 + ((t - (A - 2) * B) / (E + 1)) *
      (B * (2 ^ (2 * w) - 2 * w + 3 * E) + E + 1) + B * (2 ^ (2 * w) - 2 * w + 3 * E) +
      (t - (A - 2) * B) % (E + 1)

/-- `l3RecPos(t, …)` at the `l3Defs` table. -/
theorem l3RecPos_app_value (F : Nat) (c : Ctx) (T W A B E R C : SExpr) (t w a b e r cf : Nat)
    (hT : SExpr.evalF l3Defs F c T = (t : ℂ)) (hW : SExpr.evalF l3Defs F c W = (w : ℂ))
    (hA : SExpr.evalF l3Defs F c A = (a : ℂ)) (hB : SExpr.evalF l3Defs F c B = (b : ℂ))
    (hE : SExpr.evalF l3Defs F c E = (e : ℂ)) (hR : SExpr.evalF l3Defs F c R = (r : ℂ))
    (hC : SExpr.evalF l3Defs F c C = (cf : ℂ)) (ha : 2 ≤ a) :
    SExpr.evalF l3Defs (F + 1) c (.app "l3RecPos" [T, W, A, B, E, R, C]) =
      ((recPosN w a b e r cf t : Nat) : ℂ) := by
  rw [evalF_app_any l3Defs F c "l3RecPos" "l3RecPos" _ _ recPos_body]
  simp only [List.map_cons, List.map_nil, hT, hW, hA, hB, hE, hR, hC]
  let cc : Ctx := { c with vars := [("t", (t : ℂ)), ("wW", (w : ℂ)), ("WA", (a : ℂ)),
    ("WB", (b : ℂ)), ("lW", (e : ℂ)), ("recB", (r : ℂ)), ("cbF", (cf : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs F cc _ = _
  have v (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) :
      SExpr.evalF l3Defs F cc (.var s) = (x : ℂ) := valN_var _ _ _ _ _ hs
  have vt := v "t" t (by simp [cc, Ctx.lookupVar])
  have vw := v "wW" w (by simp [cc, Ctx.lookupVar])
  have va := v "WA" a (by simp [cc, Ctx.lookupVar])
  have vb := v "WB" b (by simp [cc, Ctx.lookupVar])
  have ve := v "lW" e (by simp [cc, Ctx.lookupVar])
  have vr := v "recB" r (by simp [cc, Ctx.lookupVar])
  have vc := v "cbF" cf (by simp [cc, Ctx.lookupVar])
  have lit (n : Nat) := evalF_lit_any l3Defs F cc n
  have hAB := evalF_mul_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ va (lit 2) ha) vb
  have hpw : SExpr.evalF l3Defs F cc ((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))) =
      ((2 ^ (2 * w) : Nat) : ℂ) :=
    valN_pow _ _ _ _ _ _ _ (lit 2) (evalF_mul_nat _ _ _ _ _ _ _ (lit 2) vw)
  have h2w := evalF_mul_nat l3Defs F cc _ _ _ _ (lit 2) vw
  have hlt2 : 2 * w < 2 ^ (2 * w) := Nat.lt_two_pow_self
  have hsw : SExpr.evalF l3Defs F cc ((((SExpr.lit 2).pow ((SExpr.lit 2).mul (.var "wW"))).sub
      ((SExpr.lit 2).mul (.var "wW"))).add ((SExpr.lit 3).mul (.var "lW"))) =
      ((2 ^ (2 * w) - 2 * w + 3 * e : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ hpw h2w hlt2.le)
      (evalF_mul_nat _ _ _ _ _ _ _ (lit 3) ve)
  have he1 := evalF_add_nat l3Defs F cc _ _ _ _ ve (lit 1)
  rw [evalF_iteCmp_l3, vt, hAB]
  unfold recPosN
  by_cases hc : t < (a - 2) * b
  · rw [if_pos hc, if_pos (by simp [cmpHolds]; exact_mod_cast hc)]
    exact evalF_add_nat _ _ _ _ _ _ _ vr vt
  · rw [if_neg hc, if_neg (by simp [cmpHolds]; exact_mod_cast (not_lt.mp hc))]
    have htd := valN_sub l3Defs F cc _ _ _ _ vt hAB (by omega)
    exact evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_sub _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ vc hpw) h2w
        (by omega)) (lit 1) (by omega))
      (evalF_mul_nat _ _ _ _ _ _ _ (valN_fdiv _ _ _ _ _ _ _ htd he1 (by omega))
        (evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ vb hsw) ve)
          (lit 1))))
      (evalF_mul_nat _ _ _ _ _ _ _ vb hsw))
      (valN_mod _ _ _ _ _ _ _ htd he1 (by omega))

/-- `l3Wrap` at any fuel above its recursion's depth. -/
theorem l3Wrap_value_ge (k G : Nat) (c : Ctx) (K W I J H R : SExpr) (w i j h r : Nat)
    (hG : k + 7 ≤ G)
    (hK : SExpr.evalF l3Defs (G - 1) c K = (k : ℂ))
    (hW : SExpr.evalF l3Defs (G - 1) c W = (w : ℂ))
    (hI : SExpr.evalF l3Defs (G - 1) c I = (i : ℂ))
    (hJ : SExpr.evalF l3Defs (G - 1) c J = (j : ℂ))
    (hH : SExpr.evalF l3Defs (G - 1) c H = (h : ℂ))
    (hR : SExpr.evalF l3Defs (G - 1) c R = (r : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) :
    SExpr.evalF l3Defs G c (.app "l3Wrap" [K, W, I, J, H, R]) =
      ((wrapN T w i j h r k : Nat) : ℂ) := by
  have e : G = (G - (k + 7)) + k + 7 := by omega
  have e1 : G - 1 = (G - (k + 7)) + k + 6 := by omega
  rw [e1] at hK hW hI hJ hH hR
  rw [e]
  exact l3Wrap_app_value k _ c K W I J H R w i j h r hK hW hI hJ hH hR T hT hp1

theorem phaseR_body : l3Defs.find? (fun p ↦ p.1 == "l3PhaseRound") =
    some ("l3PhaseRound", ⟨["u", "rec", "wW", "WA", "WB", "lW", "i", "dlog"], [],
      (SExpr.sum "k" (.var "WB") ((SExpr.app "bit" [.var "rec",
        ((SExpr.var "u").mul (.var "WB")).add (.var "k")]).mul (.app "l3Wrap" [.var "k", .var "wW",
          .var "i", (SExpr.var "u").add (.lit 2), ((SExpr.var "dlog").shr
            (((SExpr.var "u").add (.lit 2)).mul (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW")),
          .app "l3Old" [.var "u", .var "wW", .var "WB", .var "i", .var "dlog"]]))).add
      (.sum "b" ((SExpr.var "lW").add (.lit 1)) ((SExpr.app "bit" [.var "rec",
        ((((SExpr.var "WA").sub (.lit 2)).mul (.var "WB")).add ((SExpr.var "u").mul
          ((SExpr.var "lW").add (.lit 1)))).add (.var "b")]).mul
        (.app "bit" [.app "l3Old" [.var "u", .var "wW", .var "WB", .var "i", .var "dlog"],
          .var "b"])))⟩) := rfl

/-- The round's forward phase `l3PhaseRound` at the natural numbers. -/
def phaseN (T : Tables) (w A B E i rec d u : Nat) : Nat :=
  (List.range B).foldl (fun acc k ↦ acc + bitN rec (u * B + k) *
      wrapN T w i (u + 2) (d / 2 ^ ((u + 2) * w) % 2 ^ w) (oldN T w i d u) k) 0 +
    (List.range (E + 1)).foldl (fun acc b ↦ acc + bitN rec ((A - 2) * B + u * (E + 1) + b) *
      bitN (oldN T w i d u) b) 0

theorem bit_l3' : l3Defs.find? (fun p ↦ p.1 == "bit") =
    some ("bit", { params := ["e", "k"], body := .mod (.shr (.var "e") (.var "k")) (.lit 2) }) :=
  rfl

/-- `l3PhaseRound(u, rec, w, A, B, E, i, dlog)` at the `l3Defs` table. -/
theorem l3PhaseRound_value (G : Nat) (c : Ctx) (Us Rs Ws As Bs Es Is Ds : SExpr)
    (u rec w a b e i d : Nat) (hG : 2 * u + 2 * b + 20 ≤ G) (ha : 2 ≤ a)
    (hU : SExpr.evalF l3Defs (G - 1) c Us = (u : ℂ))
    (hR : SExpr.evalF l3Defs (G - 1) c Rs = (rec : ℂ))
    (hW : SExpr.evalF l3Defs (G - 1) c Ws = (w : ℂ))
    (hA : SExpr.evalF l3Defs (G - 1) c As = (a : ℂ))
    (hB : SExpr.evalF l3Defs (G - 1) c Bs = (b : ℂ))
    (hE : SExpr.evalF l3Defs (G - 1) c Es = (e : ℂ))
    (hI : SExpr.evalF l3Defs (G - 1) c Is = (i : ℂ))
    (hD : SExpr.evalF l3Defs (G - 1) c Ds = (d : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) (hcap : T.pr i ≤ 2 ^ (b * w)) :
    SExpr.evalF l3Defs G c (.app "l3PhaseRound" [Us, Rs, Ws, As, Bs, Es, Is, Ds]) =
      ((phaseN T w a b e i rec d u : Nat) : ℂ) := by
  have eG : G = (G - 1) + 1 := by omega
  rw [eG, evalF_app_any l3Defs (G - 1) c "l3PhaseRound" "l3PhaseRound" _ _ phaseR_body]
  simp only [List.map_cons, List.map_nil, hU, hR, hW, hA, hB, hE, hI, hD]
  set g := G - 1 with hg
  let cc : Ctx := { c with vars := [("u", (u : ℂ)), ("rec", (rec : ℂ)), ("wW", (w : ℂ)),
    ("WA", (a : ℂ)), ("WB", (b : ℂ)), ("lW", (e : ℂ)), ("i", (i : ℂ)), ("dlog", (d : ℂ))] ++
    c.vars }
  change SExpr.evalF l3Defs g cc _ = _
  have base (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (f : Nat) :
      SExpr.evalF l3Defs f cc (.var s) = (x : ℂ) := valN_var _ _ _ _ _ hs
  have vb := base "WB" b (by simp [cc, Ctx.lookupVar])
  have ve := base "lW" e (by simp [cc, Ctx.lookupVar])
  have he1 (f : Nat) := evalF_add_nat l3Defs f cc _ _ _ _ (ve f) (evalF_lit_any _ _ _ 1)
  unfold phaseN
  apply evalF_add_nat
  · apply valN_sum l3Defs g cc "k" _ _ b _ (vb g)
    intro k hk
    set ck := cc.withVar "k" (k : ℂ)
    have vs (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (hsk : s ≠ "k") (f : Nat) :
        SExpr.evalF l3Defs f ck (.var s) = (x : ℂ) := by
      apply valN_var; simpa [ck, Ctx.withVar, Ctx.lookupVar, hsk, Ne.symm hsk] using hs
    have vk (f : Nat) : SExpr.evalF l3Defs f ck (.var "k") = (k : ℂ) := by
      apply valN_var; simp [ck, Ctx.withVar, Ctx.lookupVar]
    have vu := vs "u" u (by simp [cc, Ctx.lookupVar]) (by decide)
    have vr := vs "rec" rec (by simp [cc, Ctx.lookupVar]) (by decide)
    have vw := vs "wW" w (by simp [cc, Ctx.lookupVar]) (by decide)
    have vB := vs "WB" b (by simp [cc, Ctx.lookupVar]) (by decide)
    have vi := vs "i" i (by simp [cc, Ctx.lookupVar]) (by decide)
    have vd := vs "dlog" d (by simp [cc, Ctx.lookupVar]) (by decide)
    have hbit := bit_value_gen l3Defs bit_l3' (g - 1) ck _ _ rec (u * b + k) (vr _)
      (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ (vu _) (vB _)) (vk _))
    rw [show g - 1 + 1 = g by omega] at hbit
    have hu2 (f : Nat) := evalF_add_nat l3Defs f ck _ _ _ _ (vu f) (evalF_lit_any _ _ _ 2)
    have hold := l3Old_value_ge u (g - 1) ck (.var "u") (.var "wW") (.var "WB") (.var "i")
      (.var "dlog") w b i d (by omega) (vu _) (vw _) (vB _) (vi _) (vd _) T hT hp1 hcap
    have hwrap := l3Wrap_value_ge k g ck (.var "k") (.var "wW") (.var "i")
      ((SExpr.var "u").add (.lit 2)) (((SExpr.var "dlog").shr (((SExpr.var "u").add (.lit 2)).mul
        (.var "wW"))).mod ((SExpr.lit 2).pow (.var "wW")))
      (.app "l3Old" [.var "u", .var "wW", .var "WB", .var "i", .var "dlog"]) w i (u + 2)
      (d / 2 ^ ((u + 2) * w) % 2 ^ w) (oldN T w i d u) (by omega) (vk _) (vw _) (vi _) (hu2 _)
      (valN_mod _ _ _ _ _ _ _ (valN_shr _ _ _ _ _ _ _ (vd _) (evalF_mul_nat _ _ _ _ _ _ _ (hu2 _)
        (vw _))) (valN_pow _ _ _ _ _ _ _ (evalF_lit_any _ _ _ 2) (vw _)) (Nat.two_pow_pos _))
      hold T hT hp1
    exact evalF_mul_nat _ _ _ _ _ _ _ hbit hwrap
  · apply valN_sum l3Defs g cc "b" _ _ (e + 1) _ (he1 g)
    intro bb hbb
    set ck := cc.withVar "b" (bb : ℂ)
    have vs (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (hsk : s ≠ "b") (f : Nat) :
        SExpr.evalF l3Defs f ck (.var s) = (x : ℂ) := by
      apply valN_var; simpa [ck, Ctx.withVar, Ctx.lookupVar, hsk, Ne.symm hsk] using hs
    have vbb (f : Nat) : SExpr.evalF l3Defs f ck (.var "b") = (bb : ℂ) := by
      apply valN_var; simp [ck, Ctx.withVar, Ctx.lookupVar]
    have vu := vs "u" u (by simp [cc, Ctx.lookupVar]) (by decide)
    have vr := vs "rec" rec (by simp [cc, Ctx.lookupVar]) (by decide)
    have vw := vs "wW" w (by simp [cc, Ctx.lookupVar]) (by decide)
    have vA := vs "WA" a (by simp [cc, Ctx.lookupVar]) (by decide)
    have vB := vs "WB" b (by simp [cc, Ctx.lookupVar]) (by decide)
    have vE := vs "lW" e (by simp [cc, Ctx.lookupVar]) (by decide)
    have vi := vs "i" i (by simp [cc, Ctx.lookupVar]) (by decide)
    have vd := vs "dlog" d (by simp [cc, Ctx.lookupVar]) (by decide)
    have hidx (f : Nat) : SExpr.evalF l3Defs f ck (((((SExpr.var "WA").sub (.lit 2)).mul
        (.var "WB")).add ((SExpr.var "u").mul ((SExpr.var "lW").add (.lit 1)))).add
          (.var "b")) = (((a - 2) * b + u * (e + 1) + bb : Nat) : ℂ) :=
      evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (vA f) (evalF_lit_any _ _ _ 2) ha) (vB f))
        (evalF_mul_nat _ _ _ _ _ _ _ (vu f) (evalF_add_nat _ _ _ _ _ _ _ (vE f) (evalF_lit_any _ _ _ 1))))
        (vbb f)
    have hbit1 := bit_value_gen l3Defs bit_l3' (g - 1) ck _ _ rec _ (vr _) (hidx _)
    have hold := l3Old_value_ge u (g - 1) ck (.var "u") (.var "wW") (.var "WB") (.var "i")
      (.var "dlog") w b i d (by omega) (vu _) (vw _) (vB _) (vi _) (vd _) T hT hp1 hcap
    have hbit2 := bit_value_gen l3Defs bit_l3' (g - 1) ck _ _ (oldN T w i d u) bb hold (vbb _)
    rw [show g - 1 + 1 = g by omega] at hbit1 hbit2
    exact evalF_mul_nat _ _ _ _ _ _ _ hbit1 hbit2

#verify_clean l3RecPos_app_value
#verify_clean l3Wrap_value_ge
#verify_clean l3PhaseRound_value

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
