import FormalRV.QParamQEC.OfGExpr

/-!
# Evaluator controls for the source-to-QEC index translation

This module checks the source-to-QEC index translation `ofGExpr` and `ofGPred`. The finite harness
compares natural-number expressions and 0/1 predicates at explicit scalar environments. Controls
cover arithmetic tree shape, truncated subtraction, conditional indices, division, remainder, table
reads, and bit tests. Populated-table controls matter: if both sides use an empty table environment,
an incorrect translation that replaces a table read by zero can pass. The deliberately incorrect
zeroing and conditional translators retain that negative coverage; they are test subjects, not
executable compilation paths.

`ifLt_image_eval`, `ofGExpr_ifLt_shape`, and `ofGPred_is_guard` are general theorems with the exact
environment parameters shown in their statements. In particular, the guard bound prevents a
parameter-branch loop from running twice. The finite comparisons alone are not a universal
evaluator-equivalence theorem, and the Lean Nat controls do not establish agreement with OCaml
machine arithmetic or its exception on division by zero.
-/

namespace FormalRV.QParamQEC

open FormalRV.QEC.Parametric
open FormalRV.QParamQEC.File (ltI leI eqI notI envOf)
open FormalRV.Shor.Program.GateLang (GExpr GPred)

/-- Points exercise zero values, both strict-order directions, ties, and monus. -/
private def pts : List (List (String × Nat)) :=
  [ []
  , [("n", 0), ("i", 0), ("k", 0), ("a", 0), ("b", 0), ("d", 0)]
  , [("n", 1), ("i", 0), ("k", 1), ("a", 2), ("b", 2), ("d", 1)]
  , [("n", 4), ("i", 7), ("k", 3), ("a", 5), ("b", 2), ("d", 3)]
  , [("n", 9), ("i", 2), ("k", 6), ("a", 1), ("b", 8), ("d", 2)] ]

private def E (pt : List (String × Nat)) : String → Nat := envOf pt

/-- At the listed points, require successful translation and equal values. -/
private def agreesWith (f : GExpr → Except String IdxExpr) (e : GExpr) : Bool :=
  pts.all (fun pt =>
    match f e with
    | .ok i    => i.eval (E pt) == GExpr.eval pt [] e
    | .error _ => false)

private def agrees (e : GExpr) : Bool := agreesWith ofGExpr e

/-- At the listed points, require the guard to match the source truth value. -/
private def predAgrees (p : GPred) : Bool :=
  pts.all (fun pt =>
    match ofGPred p with
    | .ok g    => g.eval (E pt) == (if GPred.eval pt [] p then 1 else 0)
    | .error _ => false)

private def isErr : Except String IdxExpr → Bool
  | .error _ => true
  | .ok _    => false

private def errOf : Except String IdxExpr → String
  | .error s => s
  | .ok _    => ""

private def mentions (needle hay : String) : Bool := !((hay.splitOn needle).length == 1)

#guard mentions "GExpr.div" "ofGExpr: GExpr.div REFUSED — …"
#guard !(mentions "GExpr.div" "ofGExpr: GExpr.mod REFUSED — …")

private def eWidth : GExpr := .add (.var "n") (.lit 1)
#guard agrees eWidth

private def eMul : GExpr := .mul (.lit 3) (.var "n")
#guard agrees eMul

private def ePow : GExpr := .add (.var "k") (.sub (.pow (.lit 2) (.var "d")) (.lit 1))
#guard agrees ePow

private def ePrec : GExpr := .sub (.var "n") (.add (.var "i") (.lit 1))
#guard agrees ePrec

#guard GExpr.eval [("n", 4), ("i", 7)] [] ePrec == 0
#guard GExpr.eval [("n", 4), ("i", 7)] []
         (GExpr.add (.sub (.var "n") (.var "i")) (.lit 1)) == 1

private def eTrunc : GExpr := .sub (.var "n") (.var "i")
#guard agrees eTrunc
#guard GExpr.eval [("n", 4), ("i", 7)] [] eTrunc == 0

#guard (IdxExpr.add (.sub (.var "n") (.var "i")) (.var "i")).eval (E [("n", 4), ("i", 7)]) == 7
#guard (IdxExpr.var "n").eval (E [("n", 4), ("i", 7)]) == 4

#guard agrees (.var "dim")
#guard GExpr.eval [] [] (GExpr.var "dim") == 0
#guard (IdxExpr.var "dim").eval (E []) == 0

private def eBand : GExpr :=
  .ifLt (.var "i") (.var "n") (.var "i") (.add (.var "k") (.sub (.var "i") (.var "n")))
#guard agrees eBand

private def eMax : GExpr := .ifLt (.var "a") (.var "b") (.var "b") (.var "a")
#guard agrees eMax

private def eGidBound : GExpr :=
  .ifLt (.lit 0) (.sub (.var "n") (.lit 2)) (.sub (.var "n") (.lit 2)) (.lit 0)
#guard agrees eGidBound

private def eNest : GExpr :=
  .ifLt (.var "i") (.var "n") (.ifLt (.var "a") (.var "b") (.var "a") (.var "b")) (.lit 0)
#guard agrees eNest

private def eDiv : GExpr := .div (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")

private def eMod : GExpr := .mod (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")

private def eIdx : GExpr := .idx "tSynth" (.add (.var "j") (.lit 1))

private def pBit : GPred := .testBit (.var "a") (.var "i")

private def envT : String → Nat := fun v => if v == "a" then 13 else if v == "i" then 2 else 5
private def aenvT : FormalRV.Symbolic.ArrEnv := [("tSynth", fun k => k * k + 1)]

#guard [eDiv, eMod, eIdx].all (fun e => (ofGExpr e).toOption.isSome)
#guard (ofGPred pBit).toOption.isSome

#guard (match ofGExpr eDiv with
        | .ok e => e.eval envT aenvT == GExpr.eval [("a", 13), ("i", 2), ("b", 5)] [] eDiv
        | .error _ => false)
#guard (match ofGExpr eMod with
        | .ok e => e.eval envT aenvT == GExpr.eval [("a", 13), ("i", 2), ("b", 5)] [] eMod
        | .error _ => false)

#guard (match ofGPred pBit with | .ok g => g.eval envT aenvT == 1 | .error _ => false)

#guard (match ofGPred pBit with
        | .ok g => g.eval (fun v => if v == "a" then 13 else if v == "i" then 1 else 5) aenvT == 0
        | .error _ => false)

#guard (match ofGExpr eIdx with | .ok e => e.eval envT aenvT != 0 | .error _ => false)
#guard (match ofGExpr eIdx with | .ok e => e.eval envT [] == 0 | .error _ => false)

/-- A nonzero table exposes the missing-environment and zeroing failure modes. -/
private def tbl : List (String × (Nat → Nat)) := [("tSynth", fun e => 7 * e + 9)]
#guard GExpr.eval [("j", 2)] tbl eIdx == 30
#guard GExpr.eval [("j", 2)] []  eIdx == 0

#guard GExpr.eval [("j", 2)] tbl (GExpr.add (.var "j") (.lit 1)) == 3
#guard GExpr.eval [("j", 2)] []  (GExpr.add (.var "j") (.lit 1)) == 3

private def eDeep : GExpr :=
  .add (.var "posBase") (.mul (.var "posStride") eMod)

private def pBitOfTable : GPred :=
  .testBit (.idx "T" (.add (.var "tOff") (.var "base"))) (.sub (.var "W") (.var "j"))

/-- Negative control: erase meaningful division, remainder, and table reads. -/
private def ofGExprZeroing : GExpr → Except String IdxExpr
  | .div _ _  => .ok (.lit 0)
  | .mod _ _  => .ok (.lit 0)
  | .idx _ _  => .ok (.lit 0)
  | e         => ofGExpr e

private def ptDiv : List (String × Nat) := [("W", 9), ("j", 2), ("segLen", 3)]
#guard GExpr.eval ptDiv [] eDiv == 2
#guard (match ofGExprZeroing eDiv with
        | .ok i    => i.eval (E ptDiv)
        | .error _ => 99) == 0

#guard (match ofGExpr eDiv with
        | .ok i => i.eval (E ptDiv) == GExpr.eval ptDiv [] eDiv
        | .error _ => false)

#guard (match ofGExprZeroing eIdx with
        | .ok i    => i.eval (E [("j", 2)])
        | .error _ => 99) == 0

#guard agreesWith ofGExprZeroing eIdx

/-- Compare against a populated source table; an absent target table remains detectable. -/
private def agreesWithTbl (f : GExpr → Except String IdxExpr) (e : GExpr) : Bool :=
  pts.all (fun pt =>
    match f e with
    | .ok i    => i.eval (E pt) == GExpr.eval pt tbl e
    | .error _ => false)
#guard !(agreesWithTbl ofGExprZeroing eIdx)

#guard agreesWithTbl ofGExpr eWidth
#guard agreesWithTbl ofGExpr eBand

/-- Negative control: two strict comparisons select neither branch at a tie. -/
private def ofGExprBadIfLt : GExpr → Except String IdxExpr
  | .ifLt x y a b => do
      let x' ← ofGExpr x
      let y' ← ofGExpr y
      let a' ← ofGExpr a
      let b' ← ofGExpr b
      return .add (.mul (ltI x' y') a') (.mul (ltI y' x') b')
  | e => ofGExpr e

#guard !(agreesWith ofGExprBadIfLt eMax)

#guard (match ofGExprBadIfLt eMax with
        | .ok i    => i.eval (E [("a", 2), ("b", 2)])
        | .error _ => 99) == 0
#guard GExpr.eval [("a", 2), ("b", 2)] [] eMax == 2

#guard agreesWith ofGExprBadIfLt eWidth
#guard agreesWith ofGExprBadIfLt ePrec
#guard agreesWith ofGExprBadIfLt eTrunc

/-- Negative control: this proposed indicator is already wrong when the bound is zero. -/
private def naiveGe (i n : IdxExpr) : IdxExpr := .sub (.sub i (.sub n (.lit 1))) (.sub i n)

#guard (naiveGe (.var "i") (.var "n")).eval (E [("i", 5), ("n", 3)]) == 1
#guard (notI (ltI (.var "i") (.var "n"))).eval (E [("i", 5), ("n", 3)]) == 1

#guard (naiveGe (.var "i") (.var "n")).eval (E [("i", 0), ("n", 0)]) == 0
#guard (notI (ltI (.var "i") (.var "n"))).eval (E [("i", 0), ("n", 0)]) == 1

#guard predAgrees (.nonzero (.sub (.var "n") (.lit 2)))

#guard predAgrees (.nonzero (.var "d"))

#guard predAgrees (.isZero (.var "d"))
#guard predAgrees (.isZero (.sub (.var "n") (.lit 2)))

#guard GPred.eval [("d", 0)] [] (GPred.nonzero (.var "d")) == false
#guard GPred.eval [("d", 3)] [] (GPred.nonzero (.var "d")) == true

#guard pts.all (fun pt =>
  match ofGPred (.nonzero (.var "n")) with
  | .ok g    => g.eval (E pt) == (notI (eqI (.var "n") (.lit 0))).eval (E pt)
  | .error _ => false)

/-- The Iverson-weighted sum selects the specified branch for every scalar environment. -/
theorem ifLt_image_eval (env : String → Nat) (x y a b : IdxExpr) :
    (IdxExpr.add (.mul (ltI x y) a) (.mul (notI (ltI x y)) b)).eval env
      = if x.eval env < y.eval env then a.eval env else b.eval env := by
  simp only [nexpr_eval, ltI, notI]
  by_cases h : x.eval env < y.eval env
  · have h1 : 1 - (y.eval env - x.eval env) = 0 := by omega
    simp [h, h1]
  · have h1 : y.eval env - x.eval env = 0 := by omega
    simp [h, h1]

/-- The translator emits the same conditional tree used by the semantic lemma. -/
theorem ofGExpr_ifLt_shape {x y a b : GExpr} {x' y' a' b' : IdxExpr}
    (hx : ofGExpr x = .ok x') (hy : ofGExpr y = .ok y')
    (ha : ofGExpr a = .ok a') (hb : ofGExpr b = .ok b') :
    ofGExpr (.ifLt x y a b)
      = .ok (.add (.mul (ltI x' y') a') (.mul (notI (ltI x' y')) b')) := by
  simp only [ofGExpr, hx, hy, ha, hb]
  rfl

/-- Every successfully translated predicate evaluates to at most one. -/
theorem ofGPred_is_guard {p : GPred} {g : IdxExpr} (h : ofGPred p = .ok g)
    (env : String → Nat) : g.eval env ≤ 1 := by
  cases p with

  | testBit c n =>
      cases hc : ofGExpr c with
      | error _ => simp [ofGPred, hc, bind, Except.bind] at h
      | ok c' =>
        cases hn : ofGExpr n with
        | error _ => simp [ofGPred, hc, hn, bind, Except.bind] at h
        | ok n' =>
          simp only [ofGPred, hc, hn, bind, Except.bind, pure, Except.pure] at h
          cases h
          simp only [eqI, nexpr_eval]
          exact Nat.sub_le _ _
  | isZero e =>
      cases he : ofGExpr e with
      | error m  => simp [ofGPred, he] at h
      | ok e'    =>
          simp [ofGPred, he] at h
          cases h
          simp [eqI, nexpr_eval]
  | nonzero e =>
      cases he : ofGExpr e with
      | error m  => simp [ofGPred, he] at h
      | ok e'    =>
          simp [ofGPred, he] at h
          cases h
          simp [ltI, nexpr_eval]

end FormalRV.QParamQEC
