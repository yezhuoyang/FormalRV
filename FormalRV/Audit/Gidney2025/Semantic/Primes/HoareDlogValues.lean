import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogTables

/-! The EH split and previous-prime lookup, at the instance's tables `T` (`HoareDlogTables.Tables`):
`dAtEH(nP, mx, i, k)` is `DLG[i*mx + k]` for `k < mx` and `DLH[i*my + k - mx]` otherwise, and `0`
from the prime index `nP` on. These values are used by the accumulator's telescoping invariant,
without an assumed table law. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

namespace FormalRV.Audit.Gidney2025.HoareDlogValues
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs evalF_iteCmp_any)
open HoareDlogTables

def dAtN (T : Tables) (p mx my i k : Nat) : Nat :=
  if p ≤ i then 0 else if k < mx then T.dg (i * mx + k) else T.dh (i * my + (k - mx))

def dPrevN (T : Tables) (p mx my i k : Nat) : Nat :=
  if i = 0 then 0 else dAtN T p mx my (i - 1) k

/-- Every entry is below `p - 1`, when both tables are, at the index's prime. -/
theorem dAtN_lt (T : Tables) (p mx my i k : Nat) (hp1 : 1 < T.pr i)
    (hg : ∀ k < mx, T.dg (i * mx + k) < T.pr i - 1)
    (hh : ∀ k < my, T.dh (i * my + k) < T.pr i - 1) (hk : k < mx + my) :
    dAtN T p mx my i k < T.pr i - 1 := by
  unfold dAtN
  split
  · omega
  · split
    · exact hg k (by omega)
    · exact hh (k - mx) (by omega)

@[simp] theorem dAtN_tail (T : Tables) (p mx my k : Nat) : dAtN T p mx my p k = 0 := by
  simp [dAtN]

@[simp] theorem dPrevN_succ (T : Tables) (p mx my i k : Nat) :
    dPrevN T p mx my (i + 1) k = dAtN T p mx my i k := by simp [dPrevN]

private theorem dAtD_app_value (F : Nat) (c : Ctx) (P I K : SExpr) (p i k gv : Nat)
    (T : Tables) (hT : T.At c) (hg : c.lookupVar "mx" = (gv : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c P = (p : ℂ))
    (hi : SExpr.evalF gDefs (F + 2) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 2) c K = (k : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (.app "dAtD" [P, I, K]) =
      ((if p ≤ i then 0 else T.dg (i * gv + k) : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dAtD") =
      some ("dAtD", ⟨["nP", "i", "k"], [],
        .iteCmp .le (.var "nP") (.var "i") (.lit 0)
          (.app "dgAt" [.var "i", .var "k"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2) c "dAtD" "dAtD" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hi, hk]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("i", (i : ℂ)),
    ("k", (k : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp : SExpr.evalF gDefs (F + 2) cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have hv := dgAt_app_value F cc _ _ i k gv (vi _) (vk _)
    (by simpa [cc, Ctx.lookupVar] using hg) T.dg hT.2.2.1
  simp only [evalF_iteCmp_any, vp, vi, evalF_lit_any, hv, cmpHolds,
    Complex.natCast_re, Nat.cast_le, decide_eq_true_eq]
  split_ifs <;> rfl

private theorem dAtH_app_value (F : Nat) (c : Ctx) (P I K : SExpr) (p i k gv : Nat)
    (T : Tables) (hT : T.At c) (hg : c.lookupVar "my" = (gv : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c P = (p : ℂ))
    (hi : SExpr.evalF gDefs (F + 2) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 2) c K = (k : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (.app "dAtH" [P, I, K]) =
      ((if p ≤ i then 0 else T.dh (i * gv + k) : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dAtH") =
      some ("dAtH", ⟨["nP", "i", "k"], [],
        .iteCmp .le (.var "nP") (.var "i") (.lit 0)
          (.app "dhAt" [.var "i", .var "k"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2) c "dAtH" "dAtH" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hi, hk]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("i", (i : ℂ)),
    ("k", (k : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2) cc _ = _
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp : SExpr.evalF gDefs (F + 2) cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have hv := dhAt_app_value F cc _ _ i k gv (vi _) (vk _)
    (by simpa [cc, Ctx.lookupVar] using hg) T.dh hT.2.2.2
  simp only [evalF_iteCmp_any, vp, vi, evalF_lit_any, hv, cmpHolds,
    Complex.natCast_re, Nat.cast_le, decide_eq_true_eq]
  split_ifs <;> rfl

/-- Interpret the actual split between the g and h exponent tables. -/
theorem dAtEH_app_value (F : Nat) (c : Ctx) (P M I K : SExpr) (p mx i k : Nat)
    (T : Tables) (hT : T.At c) (my : Nat) (hmx : c.lookupVar "mx" = (mx : ℂ))
    (hmy : c.lookupVar "my" = (my : ℂ))
    (hp : SExpr.evalF gDefs (F + 3) c P = (p : ℂ))
    (hm : SExpr.evalF gDefs (F + 3) c M = (mx : ℂ))
    (hi : SExpr.evalF gDefs (F + 3) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 3) c K = (k : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (.app "dAtEH" [P, M, I, K]) = (dAtN T p mx my i k : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dAtEH") =
      some ("dAtEH", ⟨["nP", "mxW", "i", "k"], [],
        .iteCmp .lt (.var "k") (.var "mxW")
          (.app "dAtD" [.var "nP", .var "i", .var "k"])
          (.app "dAtH" [.var "nP", .var "i", .sub (.var "k") (.var "mxW")])⟩) := rfl
  rw [evalF_app_any gDefs (F + 3) c "dAtEH" "dAtEH" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hm, hi, hk]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("mxW", (mx : ℂ)),
    ("i", (i : ℂ)), ("k", (k : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 3) cc _ = _
  have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vm (f : Nat) : SExpr.evalF gDefs f cc (.var "mxW") = (mx : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  rw [evalF_iteCmp_any, vk, vm]
  have htest : cmpHolds .lt (k : ℂ) (mx : ℂ) = decide (k < mx) := by
    simp [cmpHolds]
  rw [htest]
  by_cases hkm : k < mx
  · simp only [hkm, decide_true, ↓reduceIte]
    rw [dAtD_app_value F cc _ _ _ p i k mx T hT (by simpa [cc, Ctx.lookupVar] using hmx)
      (vp _) (vi _) (vk _)]
    simp [dAtN, hkm]
  · simp only [hkm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [dAtH_app_value F cc _ _ _ p i (k - mx) my T hT (by simpa [cc, Ctx.lookupVar] using hmy)
      (vp _) (vi _)
      (valN_sub _ _ _ _ _ k mx (vk _) (vm _) (by omega))]
    simp [dAtN, hkm]

/-- The previous row uses zero before the first prime and the exact preceding
table afterwards, including the final clearing iteration. -/
theorem dPrevEH_app_value (F : Nat) (c : Ctx) (P M I K : SExpr) (p mx i k : Nat)
    (T : Tables) (hT : T.At c) (my : Nat) (hmx : c.lookupVar "mx" = (mx : ℂ))
    (hmy : c.lookupVar "my" = (my : ℂ))
    (hp : SExpr.evalF gDefs (F + 4) c P = (p : ℂ))
    (hm : SExpr.evalF gDefs (F + 4) c M = (mx : ℂ))
    (hi : SExpr.evalF gDefs (F + 4) c I = (i : ℂ))
    (hk : SExpr.evalF gDefs (F + 4) c K = (k : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (.app "dPrevEH" [P, M, I, K]) =
      (dPrevN T p mx my i k : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "dPrevEH") =
      some ("dPrevEH", ⟨["nP", "mxW", "i", "k"], [],
        .iteCmp .eq (.var "i") (.lit 0) (.lit 0)
          (.app "dAtEH" [.var "nP", .var "mxW", .sub (.var "i") (.lit 1), .var "k"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 4) c "dPrevEH" "dPrevEH" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp, hm, hi, hk]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ)), ("mxW", (mx : ℂ)),
    ("i", (i : ℂ)), ("k", (k : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 4) cc _ = _
  have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "nP") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vm (f : Nat) : SExpr.evalF gDefs f cc (.var "mxW") = (mx : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vk (f : Nat) : SExpr.evalF gDefs f cc (.var "k") = (k : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  rw [evalF_iteCmp_any, vi, evalF_lit_any]
  have htest : cmpHolds .eq (i : ℂ) (0 : ℂ) = decide (i = 0) := by
    simp [cmpHolds]
  simp only [Nat.cast_zero, htest]
  by_cases hi0 : i = 0
  · simp [hi0, dPrevN]
  · simp only [hi0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [dAtEH_app_value F cc _ _ _ _ p mx (i - 1) k T hT my
      (by simpa [cc, Ctx.lookupVar] using hmx) (by simpa [cc, Ctx.lookupVar] using hmy) (vp _) (vm _)
      (valN_sub _ _ _ _ _ i 1 (vi _) (valN_lit _ _ _ _) (by omega)) (vk _)]
    simp [dPrevN, hi0]

#verify_clean dAtN_lt
#verify_clean dAtEH_app_value
#verify_clean dPrevEH_app_value
end FormalRV.Audit.Gidney2025.HoareDlogValues
