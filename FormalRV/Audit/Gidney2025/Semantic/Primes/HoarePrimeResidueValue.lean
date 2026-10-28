import FormalRV.Audit.Gidney2025.Semantic.Primes.HoareDlogAfter
import FormalRV.Audit.Gidney2025.Semantic.Primes.HoarePrimeArithmetic

/-!
# Value of the source's `resAt` label

This module evaluates the actual `resAt` label using the existing discrete-log and modular-power bridges
(`resAt_app_value`): only its five free scalar inputs matter. `resAt_stable` shows that sufficient extra
evaluator fuel does not change the label, which fixes its value across the different evaluator depths of
adjacent rows.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

namespace FormalRV.Audit.Gidney2025.HoarePrimeResidueValue
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs pAt_app_value evalF_iteCmp_any)
open HoarePrimeArithmetic HoareDlogAfter HoareDlogTelescoping HoareDlogValues HoareDlogTables

private def nextIndex : SExpr := .add (.var "i") (.lit 1)

theorem source_shape : gDefs.find? (fun p ↦ p.1 == "resAt") =
    some ("resAt", ⟨["i", "y"], [], .app "powMod"
      [.app "gpAt" [.var "i"], .app "dlogAfter" [nextIndex, .var "y"],
        .app "pAt" [.var "i"]]⟩) := rfl

/-- The source label is determined by the already proved telescoping table sum.
Only its five free scalar inputs matter; other variables and amplitude families are arbitrary. -/
theorem resAt_app_value (i F : Nat) (c : Ctx) (I Y : SExpr) (p mx d w j y : Nat)
    (T : Tables) (hT : T.At c) (hp1 : 1 < T.pr i)
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ))
    (hi : SExpr.evalF gDefs (F + 2 * i + j + w + 13) c I = (i : ℂ))
    (hy : SExpr.evalF gDefs (F + 2 * i + j + w + 13) c Y = (y : ℂ)) :
    SExpr.evalF gDefs (F + 2 * i + j + w + 14) c (.app "resAt" [I, Y]) =
      ((T.gr i ^ (weightedWindows j w y (dPrevN T p j w (i + 1)) % 2 ^ d) % T.pr i : Nat) : ℂ) := by
  rw [evalF_app_any gDefs (F + 2 * i + j + w + 13) c "resAt" "resAt" _ _ source_shape]
  simp only [List.map_cons, List.map_nil, hi, hy]
  let cc : Ctx := { c with vars := [("i", (i : ℂ)), ("y", (y : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs (F + 2 * i + j + w + 13) cc _ = _
  have cp : cc.lookupVar "P" = (p : ℂ) := by simpa [cc, Ctx.lookupVar] using hp
  have cm : cc.lookupVar "mx" = (mx : ℂ) := by simpa [cc, Ctx.lookupVar] using hm
  have cd : cc.lookupVar "D" = (d : ℂ) := by simpa [cc, Ctx.lookupVar] using hd
  have cw : cc.lookupVar "w1" = (w : ℂ) := by simpa [cc, Ctx.lookupVar] using hw
  have cj : cc.lookupVar "W1" = (j : ℂ) := by simpa [cc, Ctx.lookupVar] using hj
  have vi (f : Nat) : SExpr.evalF gDefs f cc (.var "i") = (i : ℂ) := by
    simp [evalF_var_any, cc, Ctx.lookupVar]
  have vy (f : Nat) : SExpr.evalF gDefs f cc (.var "y") = (y : ℂ) := by
    simp [evalF_var_any, cc, Ctx.lookupVar]
  have vn (f : Nat) : SExpr.evalF gDefs f cc nextIndex = ((i + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (vi f) (evalF_lit_any _ _ _ _)
  have hlog := dlogAfter_app_value (i + 1) F cc nextIndex (.var "y")
    p mx d w j y T hT cp cm cd cw cj (vn _) (vy _)
  rw [show F + 2 * (i + 1) + j + w + 10 = F + 2 * i + j + w + 12 by omega] at hlog
  exact powMod_app_value (F + 2 * i + j + w + 12) cc _ _ _ (T.gr i)
    (weightedWindows j w y (dPrevN T p j w (i + 1)) % 2 ^ d) (T.pr i)
    (gpAt_app_value (F + 2 * i + j + w + 10) cc _ i (vi _) T.gr hT.2.1) hlog
    (pAt_app_value (F + 2 * i + j + w + 10) cc _ i (vi _) T.pr hT.1) hp1

/-- At a modulus `≤ 1` the source `powMod` is `0`, whatever its base and exponent. -/
theorem powMod_app_value_le_one (F : Nat) (c : Ctx) (B E M : SExpr) (m : Nat)
    (hm : SExpr.evalF gDefs F c M = (m : ℂ)) (hle : m ≤ 1) :
    SExpr.evalF gDefs (F + 1) c (.app "powMod" [B, E, M]) = 0 := by
  have hd : gDefs.find? (fun p => p.1 == "powMod") =
      some ("powMod", ⟨["b", "ex", "md"], [],
        .iteCmp .le (.var "md") (.lit 1) (.lit 0)
          (.mod (.pow (.var "b") (.var "ex")) (.var "md"))⟩) := rfl
  rw [evalF_app_any gDefs F c "powMod" "powMod" [B, E, M] _ hd]
  simp only [List.map_cons, List.map_nil, hm]
  let cc : Ctx := { c with vars := [("b", SExpr.evalF gDefs F c B),
    ("ex", SExpr.evalF gDefs F c E), ("md", (m : ℂ))] ++ c.vars }
  change SExpr.evalF gDefs F cc _ = _
  have hmd : SExpr.evalF gDefs F cc (.var "md") = (m : ℂ) := by
    simp [cc, evalF_var_any, Ctx.lookupVar]
  rw [evalF_iteCmp_any, hmd, evalF_lit_any]
  have htest : cmpHolds .le (m : ℂ) 1 = true := by
    simp [cmpHolds]
    exact_mod_cast hle
  simp only [Nat.cast_one, htest, ↓reduceIte, evalF_lit_any, Nat.cast_zero]

/-- At a prime value `≤ 1` the source label is `0`, whatever the exponent word. -/
theorem resAt_app_value_le_one (G : Nat) (c : Ctx) (I Y : SExpr) (i : Nat)
    (T : Tables) (hT : T.At c) (hle : T.pr i ≤ 1)
    (hi : SExpr.evalF gDefs (G + 13) c I = (i : ℂ)) :
    SExpr.evalF gDefs (G + 14) c (.app "resAt" [I, Y]) = 0 := by
  rw [evalF_app_any gDefs (G + 13) c "resAt" "resAt" _ _ source_shape]
  simp only [List.map_cons, List.map_nil, hi]
  let cc : Ctx := { c with vars := [("i", (i : ℂ)), ("y", SExpr.evalF gDefs (G + 13) c Y)] ++
    c.vars }
  change SExpr.evalF gDefs (G + 12 + 1) cc _ = _
  have vi : SExpr.evalF gDefs (G + 11) cc (.var "i") = (i : ℂ) := by
    simp [evalF_var_any, cc, Ctx.lookupVar]
  exact powMod_app_value_le_one _ cc _ _ _ (T.pr i)
    (pAt_app_value (G + 10) cc _ i vi T.pr hT.1) hle

/-- Sufficient extra evaluator fuel does not change the source residue label. -/
theorem resAt_stable (i F G : Nat) (c : Ctx) (p mx d w j y : Nat)
    (T : Tables) (hT : T.At c)
    (hp : c.lookupVar "P" = (p : ℂ)) (hm : c.lookupVar "mx" = (mx : ℂ))
    (hd : c.lookupVar "D" = (d : ℂ)) (hw : c.lookupVar "w1" = (w : ℂ))
    (hj : c.lookupVar "W1" = (j : ℂ)) :
    SExpr.evalF gDefs (F + 2 * i + j + w + 14) c (.app "resAt" [.lit i, .lit y]) =
      SExpr.evalF gDefs (G + 2 * i + j + w + 14) c (.app "resAt" [.lit i, .lit y]) := by
  by_cases hp1 : 1 < T.pr i
  · rw [resAt_app_value i F c _ _ p mx d w j y T hT hp1 hp hm hd hw hj
        (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _),
      resAt_app_value i G c _ _ p mx d w j y T hT hp1 hp hm hd hw hj
        (evalF_lit_any _ _ _ _) (evalF_lit_any _ _ _ _)]
  · have zero (H : Nat) :
        SExpr.evalF gDefs (H + 2 * i + j + w + 14) c (.app "resAt" [.lit i, .lit y]) = 0 :=
      resAt_app_value_le_one (H + 2 * i + j + w) c _ _ i T hT (by omega) (evalF_lit_any _ _ _ _)
    rw [zero F, zero G]

#verify_clean source_shape
#verify_clean resAt_app_value
#verify_clean resAt_stable
#verify_clean powMod_app_value_le_one
#verify_clean resAt_app_value_le_one
end FormalRV.Audit.Gidney2025.HoarePrimeResidueValue
