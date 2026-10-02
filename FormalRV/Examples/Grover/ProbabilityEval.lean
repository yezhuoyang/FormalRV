import FormalRV.Examples.Grover.ProbabilityFormula

set_option autoImplicit false

namespace FormalRV.Examples.Grover.ProbabilityFormula

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail
open scoped BigOperators

theorem term_value (F : Nat) (c : Ctx) (n k j : Nat) (hjle : j ≤ k)
    (hn : c.lookupVar "n" = (n:ℂ)) (hk : c.lookupVar "k" = (k:ℂ))
    (hj : c.lookupVar "j" = (j:ℂ)) :
    SExpr.evalF grDefs (F+(2*k+2)) c term = Complex.ofReal (coefficient n k j) := by
  have vk (f : Nat) := valN_var grDefs f c "k" k hk
  have vj (f : Nat) := valN_var grDefs f c "j" j hj
  have ek (f : Nat) : SExpr.evalF grDefs f c (.add (.mul (.lit 2) (.var "k")) (.lit 1)) = ((2*k+1:Nat):ℂ) :=
    valN_add _ _ _ _ _ (2*k) 1 (valN_mul _ _ _ _ _ 2 k (valN_lit _ _ _ _) (vk f)) (valN_lit _ _ _ _)
  have ej (f : Nat) : SExpr.evalF grDefs f c (.add (.mul (.lit 2) (.var "j")) (.lit 1)) = ((2*j+1:Nat):ℂ) :=
    valN_add _ _ _ _ _ (2*j) 1 (valN_mul _ _ _ _ _ 2 j (valN_lit _ _ _ _) (vj f)) (valN_lit _ _ _ _)
  have ed (f : Nat) : SExpr.evalF grDefs f c (.mul (.lit 2) (.sub (.var "k") (.var "j"))) = ((2*(k-j):Nat):ℂ) :=
    valN_mul _ _ _ _ _ 2 (k-j) (valN_lit _ _ _ _) (valN_sub _ _ _ _ _ k j (vk f) (vj f) hjle)
  have hb := BinomialEval.value grDefs BinomialEval.lookup (2*k+1) (2*j+1) F c _ _ ek ej
  have hc := cos_value (F+2*k+1) c n hn
  have hs := sin_value (F+2*k+1) c n hn
  have hf : F+2*k+1+1 = F+(2*k+2) := by omega
  rw [hf] at hc hs
  simp only [show 2*k+1+1 = 2*k+2 by omega] at hb
  simp only [term,evalF_mul_any,evalF_pow_any,hb,hc,hs,ed,ej,vj,
    evalF_neg_any,evalF_lit_any,toI_natCast,zpow_natCast]
  simp only [coefficient,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_natCast]
  norm_num

theorem fold_add_sum {R : Type*} [AddCommMonoid R] (f : Nat → R) (n : Nat) :
    (List.range n).foldl (fun acc j ↦ acc + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]; rfl

theorem amp_value (F : Nat) (c : Ctx) (n k : Nat)
    (hn : c.lookupVar "n" = (n:ℂ)) (hk : c.lookupVar "k" = (k:ℂ)) :
    SExpr.evalF grDefs (F+(2*k+3)) c (.app "grvAmp" [.var "n",.var "k"]) =
      Complex.ofReal (∑ j ∈ Finset.range (k+1), coefficient n k j) := by
  rw [show F+(2*k+3) = (F+(2*k+2))+1 by omega]
  conv_lhs => rw [SExpr.evalF]
  rw [amp_lookup]
  simp only [List.map_cons,List.map_nil,evalF_var_any,hn,hk]
  let c' : Ctx := {c with vars := [("n",(n:ℂ)),("k",(k:ℂ))] ++ c.vars}
  change SExpr.evalF grDefs (F+(2*k+2)) c' (.sum "j" (.add (.var "k") (.lit 1)) term) = _
  have vb : SExpr.evalF grDefs (F+(2*k+2)) c' (.add (.var "k") (.lit 1)) = ((k+1:Nat):ℂ) :=
    valN_add _ _ _ _ _ k 1 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _)
  rw [evalF_sum_any,vb,toN_natCast,fold_add_sum]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply term_value F _ n k j (by have := Finset.mem_range.mp hj; omega)
  · simp [c',Ctx.withVar,Ctx.lookupVar]
  · simp [c',Ctx.withVar,Ctx.lookupVar]
  · simp [Ctx.withVar,Ctx.lookupVar]

theorem probability_value (F : Nat) (c : Ctx) (n k : Nat)
    (hn : c.lookupVar "n" = (n:ℂ)) (hk : c.lookupVar "k" = (k:ℂ)) :
    SExpr.evalF grDefs (F+(2*k+4)) c (.app "groverProb" [.var "n",.var "k"]) =
      Complex.ofReal ((∑ j ∈ Finset.range (k+1), coefficient n k j)^2) := by
  rw [show F+(2*k+4) = (F+(2*k+3))+1 by omega]
  conv_lhs => rw [SExpr.evalF]
  rw [prob_lookup]
  simp only [List.map_cons,List.map_nil,evalF_var_any,hn,hk]
  let c' : Ctx := {c with vars := [("n",(n:ℂ)),("k",(k:ℂ))] ++ c.vars}
  change SExpr.evalF grDefs (F+(2*k+3)) c' (.pow (.app "grvAmp" [.var "n",.var "k"]) (.lit 2)) = _
  rw [evalF_pow_any,evalF_lit_any,toI_natCast,zpow_natCast,amp_value F c' n k rfl rfl,
    Complex.ofReal_pow]

#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.term_value
#verify_clean FormalRV.Examples.Grover.ProbabilityFormula.probability_value

end FormalRV.Examples.Grover.ProbabilityFormula
