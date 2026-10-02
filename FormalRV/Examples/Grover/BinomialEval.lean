import FormalRV.Examples.Grover.Proof

set_option autoImplicit false

namespace FormalRV.Examples.Grover.BinomialEval

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.BasisRail

def binomBody : SExpr :=
  .iteCmp .eq (.var "m") (.lit 0)
    (.iteCmp .eq (.var "j") (.lit 0) (.lit 1) (.lit 0))
    (.iteCmp .eq (.var "j") (.lit 0) (.lit 1)
      (.add (.app "binom" [.sub (.var "m") (.lit 1), .var "j"])
        (.app "binom" [.sub (.var "m") (.lit 1), .sub (.var "j") (.lit 1)])))

theorem lookup : grDefs.find? (fun p ↦ p.1 == "binom") =
    some ("binom", { params := ["m","j"], body := binomBody }) := rfl

theorem unfold_call (de : DefEnv)
    (hl : de.find? (fun p ↦ p.1 == "binom") =
      some ("binom", { params := ["m","j"], body := binomBody }))
    (F : Nat) (c : Ctx) (M J : SExpr) :
    SExpr.evalF de (F+1) c (.app "binom" [M,J]) =
      SExpr.evalF de F { c with vars := [("m",SExpr.evalF de F c M),
        ("j",SExpr.evalF de F c J)] ++ c.vars } binomBody := by
  conv_lhs => rw [SExpr.evalF]
  rw [hl]
  rfl

theorem value (de : DefEnv)
    (hl : de.find? (fun p ↦ p.1 == "binom") =
      some ("binom", { params := ["m","j"], body := binomBody })) :
    ∀ (m j F : Nat) (c : Ctx) (M J : SExpr),
      (∀ f, SExpr.evalF de f c M = (m:ℂ)) →
      (∀ f, SExpr.evalF de f c J = (j:ℂ)) →
      SExpr.evalF de (F+(m+1)) c (.app "binom" [M,J]) = (Nat.choose m j:ℂ) := by
  intro m
  induction m with
  | zero =>
    intro j F c M J hM hJ
    rw [unfold_call de hl F, hM, hJ]
    cases j with
    | zero => simp [binomBody,SExpr.evalF,Ctx.lookupVar,cmpHolds]
    | succ j =>
      simp [binomBody,SExpr.evalF,Ctx.lookupVar,cmpHolds,Nat.cast_add,Nat.cast_one]
      exact_mod_cast Nat.succ_ne_zero j
  | succ m ih =>
    intro j F c M J hM hJ
    rw [show F+(m+1+1) = (F+(m+1))+1 by omega, unfold_call de hl, hM, hJ]
    let c' : Ctx := { c with vars := [("m",((m+1:Nat):ℂ)),("j",(j:ℂ))] ++ c.vars }
    have hm : ∀ f, SExpr.evalF de f c' (.var "m") = ((m+1:Nat):ℂ) := fun f ↦ valN_var de f c' _ _ rfl
    have hj : ∀ f, SExpr.evalF de f c' (.var "j") = (j:ℂ) := fun f ↦ valN_var de f c' _ _ rfl
    have hmp : ∀ f, SExpr.evalF de f c' (.sub (.var "m") (.lit 1)) = (m:ℂ) := by
      intro f
      simpa using valN_sub de f c' _ _ (m+1) 1 (hm f) (valN_lit _ _ _ _) (by omega)
    change SExpr.evalF de (F+(m+1)) c' binomBody = _
    unfold binomBody
    apply valN_iteCmp_eq de _ c' _ _ _ _ (m+1) 0 _ (hm _) (valN_lit _ _ _ _)
    · intro h; omega
    · intro _
      apply valN_iteCmp_eq de _ c' _ _ _ _ j 0 _ (hj _) (valN_lit _ _ _ _)
      · intro h; subst j; simp [SExpr.evalF]
      · intro h
        have hjp : ∀ f, SExpr.evalF de f c' (.sub (.var "j") (.lit 1)) = ((j-1:Nat):ℂ) := by
          intro f
          exact valN_sub de f c' _ _ j 1 (hj f) (valN_lit _ _ _ _) (by omega)
        rw [evalF_add_any, ih j F c' _ _ hmp hj, ih (j-1) F c' _ _ hmp hjp]
        have hjpos : 0 < j := by omega
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        simp only [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]
        ring

#verify_clean FormalRV.Examples.Grover.BinomialEval.value

end FormalRV.Examples.Grover.BinomialEval
