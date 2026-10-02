import FormalRV.Examples.Grover.BinomialEval

set_option autoImplicit false

namespace FormalRV.Examples.Grover.ProbabilityFormula

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open scoped BigOperators

def sinDef : Defn := ⟨["n"],[], .div (.lit 1) (.sqrt (.pow (.lit 2) (.var "n")))⟩
def cosDef : Defn := ⟨["n"],[], .div (.sqrt (.sub (.pow (.lit 2) (.var "n")) (.lit 1)))
  (.sqrt (.pow (.lit 2) (.var "n")))⟩
def term : SExpr := .mul
  (.mul
    (.mul (.pow (.neg (.lit 1)) (.var "j"))
      (.app "binom" [.add (.mul (.lit 2) (.var "k")) (.lit 1),
        .add (.mul (.lit 2) (.var "j")) (.lit 1)]))
    (.pow (.app "grvCos" [.var "n"]) (.mul (.lit 2) (.sub (.var "k") (.var "j")))))
  (.pow (.app "grvSin" [.var "n"]) (.add (.mul (.lit 2) (.var "j")) (.lit 1)))
def ampDef : Defn := ⟨["n","k"],[], .sum "j" (.add (.var "k") (.lit 1)) term⟩
def probDef : Defn := ⟨["n","k"],[], .pow (.app "grvAmp" [.var "n",.var "k"]) (.lit 2)⟩

theorem sin_lookup : grDefs.find? (fun p ↦ p.1 == "grvSin") = some ("grvSin",sinDef) := rfl
theorem cos_lookup : grDefs.find? (fun p ↦ p.1 == "grvCos") = some ("grvCos",cosDef) := rfl
theorem amp_lookup : grDefs.find? (fun p ↦ p.1 == "grvAmp") = some ("grvAmp",ampDef) := rfl
theorem prob_lookup : grDefs.find? (fun p ↦ p.1 == "groverProb") = some ("groverProb",probDef) := rfl

theorem sin_value (F : Nat) (c : Ctx) (n : Nat) (hn : c.lookupVar "n" = (n:ℂ)) :
    SExpr.evalF grDefs (F+1) c (.app "grvSin" [.var "n"]) =
      ((1 / Real.sqrt ((2:ℝ)^n):ℝ):ℂ) := by
  have hp : ((2:ℂ)^n).re = (2:ℝ)^n := by
    rw [show (2:ℂ) = Complex.ofReal 2 from by norm_num, ← Complex.ofReal_pow,Complex.ofReal_re]
  dsimp only [Ctx.lookupVar] at hn
  conv_lhs => rw [SExpr.evalF]
  rw [sin_lookup]
  simp only [evalF_var_any, hn]
  simp [sinDef,SExpr.evalF,Ctx.lookupVar,hn,toI_natCast,zpow_natCast,hp]

theorem cos_value (F : Nat) (c : Ctx) (n : Nat) (hn : c.lookupVar "n" = (n:ℂ)) :
    SExpr.evalF grDefs (F+1) c (.app "grvCos" [.var "n"]) =
      ((Real.sqrt ((2:ℝ)^n-1) / Real.sqrt ((2:ℝ)^n):ℝ):ℂ) := by
  have hp : ((2:ℂ)^n).re = (2:ℝ)^n := by
    rw [show (2:ℂ) = Complex.ofReal 2 from by norm_num, ← Complex.ofReal_pow,Complex.ofReal_re]
  dsimp only [Ctx.lookupVar] at hn
  conv_lhs => rw [SExpr.evalF]
  rw [cos_lookup]
  simp only [evalF_var_any, hn]
  simp [cosDef,SExpr.evalF,Ctx.lookupVar,hn,toI_natCast,zpow_natCast,hp]

noncomputable def coefficient (n k j : Nat) : ℝ :=
  (-1:ℝ)^j * (Nat.choose (2*k+1) (2*j+1):ℝ) *
    (Real.sqrt ((2:ℝ)^n-1) / Real.sqrt ((2:ℝ)^n))^(2*(k-j)) *
    (1 / Real.sqrt ((2:ℝ)^n))^(2*j+1)

#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.sin_value
#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.cos_value

end FormalRV.Examples.Grover.ProbabilityFormula
