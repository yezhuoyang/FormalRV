import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Rounds.HoareUnloop3RoundsLoop

/-!
# Rounds' ensures phase

This module gives the rounds' `ensures` phase: `l3Phase` and `popCountBelow` at the `l3Defs` table
(`l3Phase_value`, `popCount_value`), and the product of the trips' round phases is
`(-1)^(l3Phase + popCountBelow((W3a-2)*W3b, rec))` (`sign_prod`, with `sgnS` the rounds' phase).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareUnloop3RoundsLowering (trip)

theorem phaseS_body : l3Defs.find? (fun p ↦ p.1 == "l3Phase") =
    some ("l3Phase", ⟨["rec", "wW", "WA", "WB", "lW", "i", "dlog"], [],
      .sum "u" ((SExpr.var "WA").sub (.lit 2)) (.app "l3PhaseRound" [.var "u", .var "rec",
        .var "wW", .var "WA", .var "WB", .var "lW", .var "i", .var "dlog"])⟩) := rfl

theorem popC_body : l3Defs.find? (fun p ↦ p.1 == "popCountBelow") =
    some ("popCountBelow", ⟨["n", "a"], [],
      .sum "i" (.var "n") (.app "bit" [.var "a", .var "i"])⟩) := rfl

/-- `l3Phase(rec, w, A, B, E, i, dlog)` at the `l3Defs` table. -/
theorem l3Phase_value (G : Nat) (c : Ctx) (Rs Ws As Bs Es Is Ds : SExpr)
    (rec w a b e i d : Nat) (hG : 2 * a + 2 * b + 20 ≤ G) (ha : 2 ≤ a)
    (hR : SExpr.evalF l3Defs G c Rs = (rec : ℂ))
    (hW : SExpr.evalF l3Defs G c Ws = (w : ℂ))
    (hA : SExpr.evalF l3Defs G c As = (a : ℂ))
    (hB : SExpr.evalF l3Defs G c Bs = (b : ℂ))
    (hE : SExpr.evalF l3Defs G c Es = (e : ℂ))
    (hI : SExpr.evalF l3Defs G c Is = (i : ℂ))
    (hD : SExpr.evalF l3Defs G c Ds = (d : ℂ))
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i) (hcap : T.pr i ≤ 2 ^ (b * w)) :
    SExpr.evalF l3Defs (G + 1) c (.app "l3Phase" [Rs, Ws, As, Bs, Es, Is, Ds]) =
      (((List.range (a - 2)).foldl (fun acc u ↦ acc + phaseN T w a b e i rec d u) 0 : Nat) : ℂ) := by
  rw [evalF_app_any l3Defs G c "l3Phase" "l3Phase" _ _ phaseS_body]
  simp only [List.map_cons, List.map_nil, hR, hW, hA, hB, hE, hI, hD]
  let cc : Ctx := { c with vars := [("rec", (rec : ℂ)), ("wW", (w : ℂ)), ("WA", (a : ℂ)),
    ("WB", (b : ℂ)), ("lW", (e : ℂ)), ("i", (i : ℂ)), ("dlog", (d : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs G cc _ = _
  have base (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (f : Nat) :
      SExpr.evalF l3Defs f cc (.var s) = (x : ℂ) := valN_var _ _ _ _ _ hs
  have vA := base "WA" a (by simp [cc, Ctx.lookupVar])
  apply valN_sum l3Defs G cc "u" _ _ (a - 2) _
    (valN_sub _ _ _ _ _ _ _ (vA G) (evalF_lit_any _ _ _ 2) ha)
  intro u hu
  set cu := cc.withVar "u" (u : ℂ)
  have vs (s : String) (x : Nat) (hs : cc.lookupVar s = (x : ℂ)) (hsu : s ≠ "u") (f : Nat) :
      SExpr.evalF l3Defs f cu (.var s) = (x : ℂ) := by
    apply valN_var; simpa [cu, Ctx.withVar, Ctx.lookupVar, hsu, Ne.symm hsu] using! hs
  have vu (f : Nat) : SExpr.evalF l3Defs f cu (.var "u") = (u : ℂ) := by
    apply valN_var; simp [cu, Ctx.withVar, Ctx.lookupVar]
  exact l3PhaseRound_value G cu _ _ _ _ _ _ _ _ u rec w a b e i d (by omega) ha (vu _)
    (vs "rec" rec (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "wW" w (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "WA" a (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "WB" b (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "lW" e (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "i" i (by simp [cc, Ctx.lookupVar]) (by decide) _)
    (vs "dlog" d (by simp [cc, Ctx.lookupVar]) (by decide) _) T hT hp1 hcap

/-- `popCountBelow(n, a)` at the `l3Defs` table. -/
theorem popCount_value (F : Nat) (c : Ctx) (Ns As : SExpr) (n a : Nat)
    (hN : SExpr.evalF l3Defs (F + 1) c Ns = (n : ℂ))
    (hA : SExpr.evalF l3Defs (F + 1) c As = (a : ℂ)) :
    SExpr.evalF l3Defs (F + 2) c (.app "popCountBelow" [Ns, As]) =
      (((List.range n).foldl (fun acc t ↦ acc + bitN a t) 0 : Nat) : ℂ) := by
  rw [evalF_app_any l3Defs (F + 1) c "popCountBelow" "popCountBelow" _ _ popC_body]
  simp only [List.map_cons, List.map_nil, hN, hA]
  let cc : Ctx := { c with vars := [("n", (n : ℂ)), ("a", (a : ℂ))] ++ c.vars }
  change SExpr.evalF l3Defs (F + 1) cc _ = _
  apply valN_sum l3Defs (F + 1) cc "i" _ _ n _ (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar]))
  intro t ht
  exact bit_value_gen l3Defs bit_l3 F _ _ _ a t
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.withVar, Ctx.lookupVar]))
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.withVar, Ctx.lookupVar]))

/-! ### The trips' phases multiply to the rounds' phase -/

theorem sum_blocks (B : Nat) (f : Nat → Nat) : ∀ n,
    ∑ u ∈ Finset.range n, ∑ k ∈ Finset.range B, f (u * B + k) = ∑ t ∈ Finset.range (n * B), f t
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_blocks B f n, show (n + 1) * B = n * B + B by ring,
      Finset.sum_range_add]

/-- The rounds' `ensures` phase at a member's exponent. -/
noncomputable def sgnS (T : Tables) (v : String → Nat) (d : Nat) : ℂ :=
  (-1 : ℂ) ^ ((List.range (v "W3a" - 2)).foldl (fun acc u ↦ acc +
      phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i") (v "rec") d u) 0 +
    (List.range ((v "W3a" - 2) * v "W3b")).foldl (fun acc t ↦ acc + bitN (v "rec") t) 0)

/-- The product of the trips' round phases is the rounds' phase. -/
theorem sign_prod (T : Tables) (v : String → Nat) (d : Nat) :
    ∏ u ∈ Finset.range (v "W3a" - 2), sgnR T (trip v u) (0, d) = sgnS T v d := by
  have hs : ∀ u ∈ Finset.range (v "W3a" - 2), sgnR T (trip v u) (0, d) = (-1 : ℂ) ^
      (phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i") (v "rec") d
          (v "W3a" - 2 - 1 - u) +
        ∑ k ∈ Finset.range (v "W3b"), bitN (v "rec") ((v "W3a" - 2 - 1 - u) * v "W3b" + k)) := by
    intro u _
    unfold sgnR
    rw [foldl_sum]
    have e : uR (trip v u) = v "W3a" - 2 - 1 - u := by
      show v "W3a" - 3 - u = _; omega
    rw [e]
    rfl
  rw [Finset.prod_congr rfl hs, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun u ↦ phaseN T (v "w3") (v "W3a") (v "W3b") (v "ell") (v "i")
      (v "rec") d u) (v "W3a" - 2),
    Finset.sum_range_reflect (fun u ↦ ∑ k ∈ Finset.range (v "W3b"),
      bitN (v "rec") (u * v "W3b" + k)) (v "W3a" - 2),
    sum_blocks (v "W3b") (bitN (v "rec")), sgnS, foldl_sum, foldl_sum]

#verify_clean l3Phase_value
#verify_clean popCount_value
#verify_clean sign_prod

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
