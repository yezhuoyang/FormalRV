import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareContributionBounds
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeResidueValue

/-!
# Exact values of the truncated CRT contribution functions

This module evaluates the source's truncated CRT contribution functions exactly. These are bridges through
the maintained expression evaluator, not new circuit semantics. The values read the instance's tables `T`
(`resProd(P)`, `pAt(i)`, `gpAt(i)`) and the parameters `modN`, `shT`, in the source's own arithmetic
(`x % 0 = 0`, `powMod` is `0` at a modulus `≤ 1`), so they hold without side conditions. The main results
are `contribOf_app_value` (the exact coefficient), `accResidue_app_value` (the nested contribution of one
prime's residue), `approxResidue_app_value` (the approximate residue as the sum over processed primes), and
`source_prefix_step` and `source_prefix_zero`, which show that the caller prefix starts at zero and advances
by exactly the callee contribution.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 800000

namespace FormalRV.Audit.Gidney2025.HoareContributionValues
open scoped BigOperators
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value)
open HoarePrimeArithmetic HoareDlogTables

/-- Interpret the authored modular-inverse expression without assuming an inverse law. -/
theorem modInv_app_value (F : Nat) (c : Ctx) (A P : SExpr) (a p : Nat)
    (ha : SExpr.evalF gDefs (F + 1) c A = (a : ℂ))
    (hp : SExpr.evalF gDefs (F + 1) c P = (p : ℂ)) (hgt : 1 < p) :
    SExpr.evalF gDefs (F + 2) c (.app "modInv" [A, P]) =
      ((a ^ (p - 2) % p : Nat) : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "modInv") =
      some ("modInv", ⟨["a", "p"], [], .app "powMod"
        [.var "a", .sub (.var "p") (.lit 2), .var "p"]⟩) := rfl
  rw [evalF_app_any gDefs (F + 1) c "modInv" "modInv" _ _ hd]
  simp only [List.map_cons, List.map_nil, ha, hp]
  let cc : Ctx := { c with vars := [("a", (a : ℂ)), ("p", (p : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 1) cc _ = _
  have va : SExpr.evalF gDefs F cc (.var "a") = (a : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp : SExpr.evalF gDefs F cc (.var "p") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact powMod_app_value F cc _ _ _ a (p - 2) p va
    (valN_sub _ _ _ _ _ _ _ vp (evalF_lit_any _ _ _ _) (by omega)) vp hgt

def crtCoefficient (l p : Nat) : Nat := (l / p) * ((l / p) ^ (p - 2) % p)

/-- The exact source coefficient, including its integer division and modular power. -/
theorem contribOf_app_value (F : Nat) (c : Ctx) (L P : SExpr) (l p : Nat)
    (hl : SExpr.evalF gDefs (F + 2) c L = (l : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c P = (p : ℂ)) (hgt : 1 < p) :
    SExpr.evalF gDefs (F + 3) c (.app "contribOf" [L, P]) = (crtCoefficient l p : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "contribOf") =
      some ("contribOf", ⟨["LL", "p"], [], .mul (.fdiv (.var "LL") (.var "p"))
        (.app "modInv" [.fdiv (.var "LL") (.var "p"), .var "p"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2) c "contribOf" "contribOf" _ _ hd]
  simp only [List.map_cons, List.map_nil, hl, hp]
  let cc : Ctx := { c with vars := [("LL", (l : ℂ)), ("p", (p : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2) cc _ = _
  have vl (f : Nat) : SExpr.evalF gDefs f cc (.var "LL") = (l : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "p") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  have vdiv (f : Nat) : SExpr.evalF gDefs f cc (.fdiv (.var "LL") (.var "p")) =
      ((l / p : Nat) : ℂ) := valN_fdiv _ _ _ _ _ _ _ (vl f) (vp f) (by omega)
  exact evalF_mul_nat _ _ _ _ _ _ _ (vdiv _)
    (modInv_app_value F cc _ _ (l / p) p (vdiv _) (vp _) hgt)

/-- At a modulus `≤ 1` the source's `modInv` is `0` (its `powMod` is). -/
theorem modInv_app_value_le_one (F : Nat) (c : Ctx) (A P : SExpr) (p : Nat)
    (hp : SExpr.evalF gDefs (F + 1) c P = (p : ℂ)) (hle : p ≤ 1) :
    SExpr.evalF gDefs (F + 2) c (.app "modInv" [A, P]) = 0 := by
  have hd : gDefs.find? (fun q ↦ q.1 == "modInv") =
      some ("modInv", ⟨["a", "p"], [], .app "powMod"
        [.var "a", .sub (.var "p") (.lit 2), .var "p"]⟩) := rfl
  rw [evalF_app_any gDefs (F + 1) c "modInv" "modInv" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp]
  let cc : Ctx := { c with vars := [("a", SExpr.evalF gDefs (F + 1) c A), ("p", (p : ℂ))] ++
    c.vars }
  change SExpr.evalF gDefs (F + 1) cc _ = _
  have vp : SExpr.evalF gDefs F cc (.var "p") = (p : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  exact HoarePrimeResidueValue.powMod_app_value_le_one F cc _ _ _ p vp hle

/-- `contribOf(L, p)` at natural arguments: `crtCoefficient L p` when `1 < p`, and `0` otherwise
(the source's `powMod` returns `0` at a modulus `≤ 1`). -/
def contribN (l p : Nat) : Nat := if 1 < p then crtCoefficient l p else 0

/-- The source coefficient at every natural prime value, without a side condition. -/
theorem contribOf_app_value_any (F : Nat) (c : Ctx) (L P : SExpr) (l p : Nat)
    (hl : SExpr.evalF gDefs (F + 2) c L = (l : ℂ))
    (hp : SExpr.evalF gDefs (F + 2) c P = (p : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (.app "contribOf" [L, P]) = (contribN l p : ℂ) := by
  by_cases hgt : 1 < p
  · rw [contribN, ite_eq_left hgt]
    exact contribOf_app_value F c L P l p hl hp hgt
  · rw [contribN, ite_eq_right hgt]
    have hd : gDefs.find? (fun q ↦ q.1 == "contribOf") =
        some ("contribOf", ⟨["LL", "p"], [], .mul (.fdiv (.var "LL") (.var "p"))
          (.app "modInv" [.fdiv (.var "LL") (.var "p"), .var "p"])⟩) := rfl
    rw [evalF_app_any gDefs (F + 2) c "contribOf" "contribOf" _ _ hd]
    simp only [List.map_cons, List.map_nil, hl, hp]
    let cc : Ctx := { c with vars := [("LL", (l : ℂ)), ("p", (p : ℂ))] ++ c.vars }
    change SExpr.evalF gDefs (F + 2) cc _ = _
    have vl (f : Nat) : SExpr.evalF gDefs f cc (.var "LL") = (l : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vp (f : Nat) : SExpr.evalF gDefs f cc (.var "p") = (p : ℂ) := by
      simp [cc, evalF_var_any, Ctx.lookupVar]
    have vdiv (f : Nat) : SExpr.evalF gDefs f cc (.fdiv (.var "LL") (.var "p")) =
        ((l / p : Nat) : ℂ) := evalF_fdiv_nat _ _ _ _ _ _ _ (vl f) (vp f)
    rw [evalF_mul_any, vdiv, modInv_app_value_le_one F cc _ _ p (vp _) (by omega)]
    simp

/-- The source language's `%` on naturals: a zero modulus gives `0`. -/
def srcMod (x m : Nat) : Nat := if m = 0 then 0 else x % m

theorem srcMod_of_pos (x m : Nat) (h : 0 < m) : srcMod x m = x % m := by
  simp [srcMod, Nat.pos_iff_ne_zero.mp h]

theorem srcMod_le (x m : Nat) : srcMod x m ≤ m - 1 := by
  unfold srcMod
  split
  · omega
  · have := Nat.mod_lt x (by omega : 0 < m)
    omega

/-- `%` at any natural modulus, in the source language's convention. -/
theorem valN_srcMod (F : Nat) (c : Ctx) (a b : SExpr) (x y : Nat)
    (ha : SExpr.evalF gDefs F c a = (x : ℂ)) (hb : SExpr.evalF gDefs F c b = (y : ℂ)) :
    SExpr.evalF gDefs F c (.mod a b) = (srcMod x y : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have h0 : toI (((0 : ℕ) : ℂ)) = 0 := by simp [toI]
    rw [evalF_mod_any, hb, ite_eq_left h0]
    simp [srcMod]
  · rw [srcMod, ite_eq_right hy]
    exact valN_mod _ _ _ _ _ _ _ ha hb (Nat.pos_of_ne_zero hy)

/-- **The residue-system modulus** `resProd(P) = Π i < P . pAt(i)` at the instance's primes. -/
def resProdN (T : Tables) (P : Nat) : Nat := ∏ k ∈ Finset.range P, T.pr k

private theorem foldl_range_mul_eq_prod' (g : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun a k ↦ a * g k) 1 = ∏ k ∈ Finset.range n, g k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.prod_range_succ]
    simpa only [List.foldl_cons, List.foldl_nil, ih]

/-- `resProd(nP)` reads the context's prime table. -/
theorem resProd_app_value (F : Nat) (c : Ctx) (Pe : SExpr) (p : Nat) (T : Tables) (hT : T.At c)
    (hp : SExpr.evalF gDefs (F + 2) c Pe = (p : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (.app "resProd" [Pe]) = (resProdN T p : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "resProd") =
      some ("resProd", ⟨["nP"], [], .prod "i" (.var "nP") (.app "pAt" [.var "i"])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2) c "resProd" "resProd" _ _ hd]
  simp only [List.map_cons, List.map_nil, hp]
  let cc : Ctx := { c with vars := [("nP", (p : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2) cc _ = _
  have hv := valN_prod gDefs (F + 2) cc "i" (.var "nP") (.app "pAt" [.var "i"]) p T.pr
    (valN_var _ _ _ _ _ (by simp [cc, Ctx.lookupVar]))
    (fun k _ ↦ pAt_app_value F (cc.withVar "i" (k : ℂ)) (.var "i") k
      (valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar])) T.pr hT.1)
  rw [hv, resProdN, foldl_range_mul_eq_prod']

/-- The modulus over a prime column read off a list is the list's product: a certified instance
states its primes as a list (`T.pr k = l.getD k 0`) and its facts about the modulus as `l.prod`. -/
theorem resProdN_eq_list_prod (T : Tables) (l : List Nat)
    (h : ∀ k < l.length, T.pr k = l.getD k 0) : resProdN T l.length = l.prod := by
  rw [resProdN, Finset.prod_range, ← Fin.prod_univ_getElem l]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [h i i.isLt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]

/-- The modulus of the 40-bit fixture: the product of its six primes `ResourceProof.pAtN`, for any
tables with that prime column. -/
theorem resProdN_fixture (T : Tables) (h : T.pr = ResourceProof.pAtN) :
    resProdN T 6 = 14133829451403530443738076891 := by
  simp only [resProdN, h, Finset.prod_range_succ, Finset.prod_range_zero, ResourceProof.pAtN]
  norm_num

/-- The CRT contribution after truncating the complete selected window, in the source's own
arithmetic: `contribOf(resProd(P), pAt(i)) * 2^(j*w) * addr % resProd(P) % modN >> shT`, reduced
modulo `Mtrunc(modN, shT)`, with the source's `x % 0 = 0`. -/
def windowContribution (T : Tables) (P N t w i j addr : Nat) : Nat :=
  srcMod (srcMod (srcMod (contribN (resProdN T P) (T.pr i) * 2 ^ (j * w) * addr)
    (resProdN T P)) N / 2 ^ t) (N / 2 ^ t)

/-- Every window value is at most `Mtrunc(modN, shT) - 1`. -/
theorem windowContribution_le (T : Tables) (P N t w i j addr : Nat) :
    windowContribution T P N t w i j addr ≤ N / 2 ^ t - 1 :=
  srcMod_le _ _

theorem windowContribution_lt (T : Tables) (P N t w i j addr : Nat) (h : 0 < N / 2 ^ t) :
    windowContribution T P N t w i j addr < N / 2 ^ t := by
  have := windowContribution_le T P N t w i j addr
  omega

/-- With a prime above `1`, a positive residue-system modulus and a positive `modN`, the window
value is the plain natural-number CRT formula. -/
theorem windowContribution_eq (T : Tables) (P N t w i j addr : Nat) (hp1 : 1 < T.pr i)
    (hL : 0 < resProdN T P) (hN : 0 < N) :
    windowContribution T P N t w i j addr =
      ((crtCoefficient (resProdN T P) (T.pr i) * 2 ^ (j * w) * addr % resProdN T P % N)
        / 2 ^ t) % (N / 2 ^ t) := by
  unfold windowContribution
  rw [contribN, ite_eq_left hp1, srcMod_of_pos _ _ hL, srcMod_of_pos _ _ hN]
  unfold srcMod
  split
  · next h0 =>
    have hlt : N < 2 ^ t := by
      by_contra hc
      have := Nat.div_pos (Nat.le_of_not_lt hc) (Nat.two_pow_pos t)
      omega
    rw [h0, Nat.mod_zero]
    symm
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le (Nat.mod_lt _ hN) hlt.le
  · rfl

/-- The public lookup computes the whole window before reducing and truncating it. -/
theorem lookup4_app_value (F : Nat) (c : Ctx) (W I J A : SExpr) (w i j addr : Nat)
    (T : Tables) (hT : T.At c) (P N t : Nat) (hP : c.lookupVar "P" = (P : ℂ))
    (hN : c.lookupVar "modN" = (N : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ))
    (hw : SExpr.evalF gDefs (F + w + 4) c W = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + w + 4) c I = (i : ℂ))
    (hj : SExpr.evalF gDefs (F + w + 4) c J = (j : ℂ))
    (ha : SExpr.evalF gDefs (F + w + 4) c A = (addr : ℂ)) :
    SExpr.evalF gDefs (F + w + 5) c (.app "lookup4Val" [W, I, J, A]) =
      (windowContribution T P N t w i j addr : ℂ) := by
  rw [evalF_app_any gDefs (F + w + 4) c "lookup4Val" "lookup4Val" _ _
    HoareContributionBounds.lookup_body_shape]
  simp only [List.map_cons, List.map_nil, hw, hi, hj, ha]
  let cc : Ctx := { c with vars := [("wW", (w : ℂ)), ("i", (i : ℂ)),
    ("j", (j : ℂ)), ("addr", (addr : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + w + 4) cc HoareContributionBounds.lookupBody = _
  have cP : cc.lookupVar "P" = (P : ℂ) := by simpa [cc, Ctx.lookupVar] using! hP
  have cN : cc.lookupVar "modN" = (N : ℂ) := by simpa [cc, Ctx.lookupVar] using! hN
  have cT : cc.lookupVar "shT" = (t : ℂ) := by simpa [cc, Ctx.lookupVar] using! ht
  have vL (f : Nat) := resProd_app_value f cc (.var "P") P T hT (valN_var _ _ _ _ _ cP)
  have vc := contribOf_app_value_any (F + w + 1) cc (.app "resProd" [.var "P"])
    (.app "pAt" [.var "i"]) (resProdN T P) (T.pr i) (vL (F + w))
    (pAt_app_value (F + w + 1) cc _ i (valN_var _ _ _ _ _ rfl) T.pr hT.1)
  have vpow := valN_pow gDefs (F + w + 4) cc (.lit 2) (.mul (.var "j") (.var "wW"))
    2 (j * w) (evalF_lit_any _ _ _ _)
    (evalF_mul_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
  have vx := evalF_mul_nat gDefs (F + w + 4) cc _ (.var "addr") _ addr
    (evalF_mul_nat _ _ _ _ _ _ _ vc vpow) (valN_var _ _ _ _ _ rfl)
  have vl := valN_srcMod (F + w + 4) cc _ _ _ (resProdN T P) vx (vL (F + w + 1))
  have vn := valN_srcMod (F + w + 4) cc _ (.var "modN") _ N vl (valN_var _ _ _ _ _ cN)
  have vs := valN_shr gDefs (F + w + 4) cc _ (.var "shT") _ t vn (valN_var _ _ _ _ _ cT)
  have vm := HoareContributionBounds.mtrunc_app_value (F + w + 3) cc
    (.var "modN") (.var "shT") N t (valN_var _ _ _ _ _ cN) (valN_var _ _ _ _ _ cT)
  exact valN_srcMod (F + w + 4) cc _ _ _ _ vs vm

def contributionValue (T : Tables) (P N t windows w i r : Nat) : Nat :=
  ∑ j ∈ Finset.range windows, windowContribution T P N t w i j ((r / 2 ^ (j * w)) % 2 ^ w)

private def contributionBody : SExpr := .app "lookup4Val"
  [.var "w4", .var "i", .var "j",
    .mod (.shr (.var "r") (.mul (.var "j") (.var "w4"))) (.pow (.lit 2) (.var "w4"))]

/-- Interpret every window of the actual source contribution sum. -/
theorem accContrib_app_value (F : Nat) (c : Ctx) (I R : SExpr) (windows w i r : Nat)
    (T : Tables) (hT : T.At c) (P N t : Nat) (hP : c.lookupVar "P" = (P : ℂ))
    (hN : c.lookupVar "modN" = (N : ℂ)) (ht : c.lookupVar "shT" = (t : ℂ))
    (hwindows : c.lookupVar "W4" = (windows : ℂ)) (hw : c.lookupVar "w4" = (w : ℂ))
    (hi : SExpr.evalF gDefs (F + w + 5) c I = (i : ℂ))
    (hr : SExpr.evalF gDefs (F + w + 5) c R = (r : ℂ)) :
    SExpr.evalF gDefs (F + w + 6) c (.app "accContrib" [I, R]) =
      (contributionValue T P N t windows w i r : ℂ) := by
  have hd : gDefs.find? (fun q ↦ q.1 == "accContrib") =
      some ("accContrib", ⟨["i", "r"], [], .sum "j" (.var "W4") contributionBody⟩) := rfl
  rw [evalF_app_any gDefs (F + w + 5) c "accContrib" "accContrib" _ _ hd]
  simp only [List.map_cons, List.map_nil, hi, hr]
  let cc : Ctx := { c with vars := [("i", (i : ℂ)), ("r", (r : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + w + 5) cc _ = _
  have hcount : SExpr.evalF gDefs (F + w + 5) cc (.var "W4") = (windows : ℂ) := by
    simpa [cc, evalF_var_any, Ctx.lookupVar] using! hwindows
  have hcell (j : Nat) : SExpr.evalF gDefs (F + w + 5) (cc.withVar "j" (j : ℂ))
      contributionBody =
        (windowContribution T P N t w i j ((r / 2 ^ (j * w)) % 2 ^ w) : ℂ) := by
    let cj := cc.withVar "j" (j : ℂ)
    have vw : SExpr.evalF gDefs (F + w + 4) cj (.var "w4") = (w : ℂ) := by
      simpa [cj, cc, Ctx.withVar, evalF_var_any, Ctx.lookupVar] using! hw
    have vi : SExpr.evalF gDefs (F + w + 4) cj (.var "i") = (i : ℂ) :=
      valN_var _ _ _ _ _ rfl
    have vj : SExpr.evalF gDefs (F + w + 4) cj (.var "j") = (j : ℂ) :=
      valN_var _ _ _ _ _ rfl
    have vr : SExpr.evalF gDefs (F + w + 4) cj (.var "r") = (r : ℂ) :=
      valN_var _ _ _ _ _ rfl
    have jP : cj.lookupVar "P" = (P : ℂ) := by
      simpa [cj, cc, Ctx.withVar, Ctx.lookupVar] using! hP
    have jN : cj.lookupVar "modN" = (N : ℂ) := by
      simpa [cj, cc, Ctx.withVar, Ctx.lookupVar] using! hN
    have jT : cj.lookupVar "shT" = (t : ℂ) := by
      simpa [cj, cc, Ctx.withVar, Ctx.lookupVar] using! ht
    have vm := evalF_mul_nat gDefs (F + w + 4) cj _ _ j w vj vw
    have vs := valN_shr gDefs (F + w + 4) cj _ _ r (j * w) vr vm
    have vp := valN_pow gDefs (F + w + 4) cj (.lit 2) (.var "w4")
      2 w (evalF_lit_any _ _ _ _) vw
    exact lookup4_app_value F cj _ _ _ _ w i j _ T hT P N t jP jN jT vw vi vj
      (valN_mod _ _ _ _ _ _ _ vs vp (Nat.two_pow_pos w))
  simpa only [contributionValue, foldl_range_add_eq_sum] using!
    valN_sum gDefs (F + w + 5) cc "j" (.var "W4") contributionBody windows
      (fun j ↦ windowContribution T P N t w i j ((r / 2 ^ (j * w)) % 2 ^ w))
      hcount (fun j _ ↦ hcell j)

/-- The source residue label `resAt(i, y)` as a natural number: the selected power below
`pAt(i)` when `1 < pAt(i)`, and `0` otherwise (the source's `powMod` at a modulus `≤ 1`). -/
def residueValue (T : Tables) (p d w j i y : Nat) : Nat :=
  if 1 < T.pr i then
    T.gr i ^ (HoareDlogTelescoping.weightedWindows j w y
      (HoareDlogValues.dPrevN T p j w (i + 1)) % 2 ^ d) % T.pr i
  else 0

theorem residueValue_of_lt (T : Tables) (p d w j i y : Nat) (hp1 : 1 < T.pr i) :
    residueValue T p d w j i y =
      T.gr i ^ (HoareDlogTelescoping.weightedWindows j w y
        (HoareDlogValues.dPrevN T p j w (i + 1)) % 2 ^ d) % T.pr i := by
  rw [residueValue, ite_eq_left hp1]

/-- Evaluate the actual nested contribution of the residue produced at prime i. -/
theorem accResidue_app_value (i F : Nat) (c : Ctx) (I Y : SExpr)
    (p mx d w j windows w4 y : Nat) (T : Tables) (hT : T.At c) (N t : Nat)
    (hN : c.lookupVar "modN" = (N : ℂ))
    (ht : c.lookupVar "shT" = (t : ℂ))
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ)) (hwin : c.lookupVar "W4" = (windows : ℂ))
    (hw4 : c.lookupVar "w4" = (w4 : ℂ))
    (hi : ∀ f, SExpr.evalF gDefs f c I = (i : ℂ))
    (hy : ∀ f, SExpr.evalF gDefs f c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + 2 * i + j + w + w4 + 20) c
      (.app "accContrib" [I, .app "resAt" [I, Y]]) =
      (contributionValue T p N t windows w4 i (residueValue T p d w j i y) : ℂ) := by
  have hr : SExpr.evalF gDefs (F + w4 + 5 + 2 * i + j + w + 14) c (.app "resAt" [I, Y]) =
      (residueValue T p d w j i y : ℂ) := by
    by_cases hp1 : 1 < T.pr i
    · rw [residueValue_of_lt T p d w j i y hp1]
      exact HoarePrimeResidueValue.resAt_app_value i (F + w4 + 5) c I Y
        p mx d w j y T hT hp1 hp hm hd hw hj (hi _) (hy _)
    · rw [residueValue, ite_eq_right hp1, Nat.cast_zero]
      exact HoarePrimeResidueValue.resAt_app_value_le_one (F + w4 + 5 + 2 * i + j + w) c I Y
        i T hT (by omega) (hi _)
  have hval := accContrib_app_value (F + 2 * i + j + w + 14) c I
    (.app "resAt" [I, Y]) windows w4 i (residueValue T p d w j i y)
    T hT p N t hp hN ht hwin hw4 (hi _) (by
      rw [show F + 2 * i + j + w + 14 + w4 + 5 =
        F + w4 + 5 + 2 * i + j + w + 14 by omega]
      exact hr)
  rw [show F + 2 * i + j + w + 14 + w4 + 6 =
    F + 2 * i + j + w + w4 + 20 by omega] at hval
  exact hval

def residuePrefix (T : Tables) (n p d w j windows w4 N t y : Nat) : Nat :=
  ∑ i ∈ Finset.range n,
    contributionValue T p N t windows w4 i (residueValue T p d w j i y)

/-- The parsed approximate-residue expression is exactly the sum of the processed primes.
The common fuel bound covers every executed index, rather than assuming fuel stability. -/
theorem approxResidue_app_value (n F : Nat) (c : Ctx) (Ne Y : SExpr)
    (p mx d w j windows w4 y : Nat) (T : Tables) (hT : T.At c) (N t : Nat)
    (hN : c.lookupVar "modN" = (N : ℂ))
    (ht : c.lookupVar "shT" = (t : ℂ))
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ)) (hwin : c.lookupVar "W4" = (windows : ℂ))
    (hw4 : c.lookupVar "w4" = (w4 : ℂ))
    (hn : SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 20) c Ne = (n : ℂ))
    (hy : SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 20) c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 21) c (.app "approxResidue" [Ne, Y]) =
      (residuePrefix T n p d w j windows w4 N t y : ℂ) := by
  have hshape : gDefs.find? (fun q ↦ q.1 == "approxResidue") =
      some ("approxResidue", ⟨["nP", "y"], [], .sum "i" (.var "nP")
        (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]])⟩) := rfl
  rw [evalF_app_any gDefs (F + 2 * n + j + w + w4 + 20) c
    "approxResidue" "approxResidue" _ _ hshape]
  simp only [List.map_cons, List.map_nil, hn, hy]
  let cc : Ctx := { c with vars := [("nP", (n : ℂ)), ("y", (y : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 20) cc _ = _
  have hcount : SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 20) cc (.var "nP") =
      (n : ℂ) := valN_var _ _ _ _ _ rfl
  have hcell (i : Nat) (hi : i < n) :
      SExpr.evalF gDefs (F + 2 * n + j + w + w4 + 20) (cc.withVar "i" (i : ℂ))
        (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]) =
        (contributionValue T p N t windows w4 i (residueValue T p d w j i y) : ℂ) := by
    let ci := cc.withVar "i" (i : ℂ)
    have cp : ci.lookupVar "P" = (p : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hp
    have cm : ci.lookupVar "mx" = (mx : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hm
    have cN : ci.lookupVar "modN" = (N : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hN
    have cT : ci.lookupVar "shT" = (t : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! ht
    have cd : ci.lookupVar "D" = (d : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hd
    have cw : ci.lookupVar "w1" = (w : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hw
    have cj : ci.lookupVar "W1" = (j : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hj
    have cwin : ci.lookupVar "W4" = (windows : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hwin
    have cw4 : ci.lookupVar "w4" = (w4 : ℂ) := by
      simpa [ci, cc, Ctx.withVar, Ctx.lookupVar] using! hw4
    have hval := accResidue_app_value i (F + 2 * (n - i)) ci (.var "i") (.var "y")
      p mx d w j windows w4 y T hT N t cN cT cp cm cd cw cj cwin cw4
      (fun f ↦ valN_var _ f _ _ _ rfl) (fun f ↦ valN_var _ f _ _ _ rfl)
    rw [show F + 2 * (n - i) + 2 * i + j + w + w4 + 20 =
      F + 2 * n + j + w + w4 + 20 by omega] at hval
    exact hval
  simpa only [residuePrefix, foldl_range_add_eq_sum] using!
    valN_sum gDefs (F + 2 * n + j + w + w4 + 20) cc "i" (.var "nP")
      (.app "accContrib" [.var "i", .app "resAt" [.var "i", .var "y"]]) n
      (fun i ↦ contributionValue T p N t windows w4 i (residueValue T p d w j i y))
      hcount hcell

def prefixFuel (v : String → Nat) (n : Nat) : Nat :=
  2 * n + v "W1" + v "w1" + v "w4" + 21

/-- An explicit lower bound suffices for the caller's actual prefix expression. -/
theorem prefix_at_fuel (fuel n y : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v n ≤ fuel) :
    SExpr.evalF gDefs fuel c (.app "approxResidue" [.lit n, .lit y]) =
      (residuePrefix T n (v "P") (v "D") (v "w1") (v "W1")
        (v "W4") (v "w4") (v "modN") (v "shT") y : ℂ) := by
  have hval := approxResidue_app_value n (fuel - prefixFuel v n) c (.lit n) (.lit y)
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") (v "W4") (v "w4") y T hT
    (v "modN") (v "shT") (hv "modN") (hv "shT")
    (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1") (hv "W4") (hv "w4")
    (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)
  rw [show fuel - prefixFuel v n + 2 * n + v "W1" + v "w1" + v "w4" + 21 = fuel by
    unfold prefixFuel at *; omega] at hval
  exact hval

/-- The same bound covers the callee's nested residue/contribution expression. -/
theorem contribution_at_fuel (fuel i y : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v i ≤ fuel) :
    SExpr.evalF gDefs fuel c
      (.app "accContrib" [.lit i, .app "resAt" [.lit i, .lit y]]) =
      (contributionValue T (v "P") (v "modN") (v "shT") (v "W4") (v "w4") i
        (residueValue T (v "P") (v "D") (v "w1") (v "W1") i y) : ℂ) := by
  have hval := accResidue_app_value i (fuel - prefixFuel v i + 1) c (.lit i) (.lit y)
    (v "P") (v "mx") (v "D") (v "w1") (v "W1") (v "W4") (v "w4") y T hT
    (v "modN") (v "shT") (hv "modN") (hv "shT")
    (hv "P") (hv "mx") (hv "D") (hv "w1") (hv "W1") (hv "W4") (hv "w4")
    (fun f ↦ evalF_lit_any _ f _ _) (fun f ↦ evalF_lit_any _ f _ _)
  rw [show fuel - prefixFuel v i + 1 + 2 * i + v "W1" + v "w1" + v "w4" + 20 = fuel by
    unfold prefixFuel at *; omega] at hval
  exact hval

/-- The actual source caller prefix advances by precisely the actual callee contribution.
Both sides use one evaluator depth; no arithmetic handoff is assumed. -/
theorem source_prefix_step (fuel i y : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v (i + 1) ≤ fuel) :
    SExpr.evalF gDefs fuel c (.app "approxResidue" [.lit (i + 1), .lit y]) =
      SExpr.evalF gDefs fuel c (.add (.app "approxResidue" [.lit i, .lit y])
        (.app "accContrib" [.lit i, .app "resAt" [.lit i, .lit y]])) := by
  have hfi : prefixFuel v i ≤ fuel := by unfold prefixFuel at *; omega
  rw [evalF_add_any, prefix_at_fuel fuel (i + 1) y c v hv T hT hf,
    prefix_at_fuel fuel i y c v hv T hT hfi, contribution_at_fuel fuel i y c v hv T hT hfi]
  simp only [residuePrefix, Finset.sum_range_succ, Nat.cast_add]

/-- The invariant's initial accumulator contribution is zero at the same sufficient fuel. -/
theorem source_prefix_zero (fuel y : Nat) (c : Ctx) (v : String → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ)) (T : Tables) (hT : T.At c)
    (hf : prefixFuel v 0 ≤ fuel) :
    SExpr.evalF gDefs fuel c (.app "approxResidue" [.lit 0, .lit y]) = 0 := by
  rw [prefix_at_fuel fuel 0 y c v hv T hT hf]
  simp [residuePrefix]

#verify_clean modInv_app_value
#verify_clean modInv_app_value_le_one
#verify_clean contribOf_app_value
#verify_clean contribOf_app_value_any
#verify_clean srcMod_le
#verify_clean valN_srcMod
#verify_clean resProd_app_value
#verify_clean resProdN_eq_list_prod
#verify_clean resProdN_fixture
#verify_clean windowContribution_le
#verify_clean windowContribution_lt
#verify_clean windowContribution_eq
#verify_clean lookup4_app_value
#verify_clean accContrib_app_value
#verify_clean residueValue_of_lt
#verify_clean accResidue_app_value
#verify_clean approxResidue_app_value
#verify_clean prefix_at_fuel
#verify_clean contribution_at_fuel
#verify_clean source_prefix_step
#verify_clean source_prefix_zero
end FormalRV.Audit.Gidney2025.HoareContributionValues
