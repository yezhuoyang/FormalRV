import FormalRV.QParamPPM.ToCirc
import FormalRV.Verifier.ProofGate

/-! Capture-avoiding symbolic substitution used by the production PPM inliner. -/

set_option autoImplicit false

namespace FormalRV.QParamPPM

open FormalRV.Shor.Program.GateLang

private theorem name_length_le (names : List String) (s : String) (hs : s ∈ names) :
    s.toList.length ≤ names.foldr (fun s n ↦ max s.toList.length n) 0 := by
  induction names with
  | nil => simp at hs
  | cons a rest ih =>
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact Nat.le_max_left _ _
      · exact (ih hs).trans (Nat.le_max_right _ _)

/-- Freshness is proved for arbitrary names, including adversarial generated-looking names. -/
theorem freshScalar_not_mem (names : List String) :
    QParamPPMAST.freshScalar names ∉ names := by
  intro h
  have hlen := name_length_le names _ h
  simp only [QParamPPMAST.freshScalar, String.toList_ofList, List.length_replicate] at hlen
  omega

/-- A binder chosen by substitution cannot capture any protected caller scalar. -/
theorem underBinder_avoids (σ : List (String × GExpr)) (v : String)
    (body : QParamPPMAST) (avoid : List String) :
    (QParamPPMAST.underBinder σ v body avoid).1 ∉
      avoid ++ (σ.filter (fun p ↦ p.1 != v)).flatMap (fun p ↦ p.2.freeVars []) := by
  unfold QParamPPMAST.underBinder
  dsimp only
  split
  · intro h
    apply freshScalar_not_mem
      (v :: (body.scalarNames ++
        (σ.filter (fun p ↦ p.1 != v)).map Prod.fst ++
        (avoid ++ (σ.filter (fun p ↦ p.1 != v)).flatMap (fun p ↦ p.2.freeVars []))))
    simp only [List.mem_cons, List.mem_append] at h ⊢
    tauto
  · simpa using ‹¬ (avoid ++
      (σ.filter (fun p ↦ p.1 != v)).flatMap (fun p ↦ p.2.freeVars [])).contains v = true›

/-- Unshadowed formal substitutions still reach a nested call's placement expression. -/
theorem nested_call_placement :
    (QParamPPMAST.call "inner" [.var "n"] (MapExpr.shift (.var "off"))).substE
      [("n", .lit 2), ("off", .lit 5)] =
      .call "inner" [.lit 2] (MapExpr.shift (.lit 5)) := by rfl

/-- Both associations of a symbolic shift inline, including a scalar-variable offset. -/
theorem symbolic_shift_inlines (off : String) :
    ToCirc.inlineCalls [{ name := "g", params := [], body := .nop }] 2
      (.call "g" [] (MapExpr.shift (.var off))) = .embed (.var off) .nop := by
  simp [ToCirc.inlineCalls, MapExpr.shift, QParamPPMAST.substE,
    QParamPPMAST.substEWithAvoid, QParamPPMAST.embedHygienic]
  exact Eq.symm

/-- A nested shadowing loop does not consume a substitution intended for its outer binder. -/
theorem nested_shadowing :
    (QParamPPMAST.forRange "i" (.lit 0) (.lit 2)
      (.app (.frameP [⟨.var "k", .x, .q⟩])
        (.forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.var "i", .x, .q⟩])))).substE
      [("k", .var "i")] =
      .forRange "__" (.lit 0) (.lit 2)
        (.app (.frameP [⟨.var "i", .x, .q⟩])
          (.forRange "__" (.lit 0) (.lit 2) (.frameP [⟨.var "__", .x, .q⟩]))) := by rfl

/-- Bounds stay in the enclosing scope; only occurrences in the loop body are renamed. -/
theorem loop_bound_scope :
    (QParamPPMAST.forRangeH "i" (.var "k") (.add (.var "k") (.lit 2))
      (.frameP [⟨.var "k", .x, .q⟩])).substE [("k", .var "i")] =
      .forRangeH "__" (.var "i") (.add (.var "i") (.lit 2))
        (.frameP [⟨.var "i", .x, .q⟩]) := by rfl

/-- Descending loops use the same capture-avoiding binder rule. -/
theorem descending_capture :
    (QParamPPMAST.forRangeDown "i" (.lit 2) (.frameP [⟨.var "k", .x, .q⟩])).substE
      [("k", .var "i")] =
      .forRangeDown "__" (.lit 2) (.frameP [⟨.var "i", .x, .q⟩]) := by rfl

/-- Avoidance includes nested binders, so a generated-looking name is not accidentally captured. -/
theorem existing_fresh_name :
    (QParamPPMAST.forRange "i" (.lit 0) (.lit 2)
      (.frameP [⟨.var "k", .x, .q⟩, ⟨.var "__", .z, .q⟩])).substE
      [("k", .var "i")] =
      .forRange "___" (.lit 0) (.lit 2)
        (.frameP [⟨.var "i", .x, .q⟩, ⟨.var "__", .z, .q⟩]) := by rfl

/-- Arguments and placement are both substituted through a nested gadget call. -/
theorem nested_inlining :
    ToCirc.inlineCalls
      [{ name := "outer", params := ["k", "off"],
         body := .call "inner" [.var "k"] (MapExpr.shift (.var "off")) },
       { name := "inner", params := ["n"],
         body := .forRange "i" (.lit 0) (.lit 2) (.frameP [⟨.var "n", .x, .q⟩]) }]
      4 (.call "outer" [.var "i", .lit 5] MapExpr.idM) =
      .embed (.lit 5)
        (.forRange "__" (.lit 0) (.lit 2) (.frameP [⟨.var "i", .x, .q⟩])) := by rfl

/-- Reversed calls use an explicitly compiled reverse gadget, preserving its measurement order. -/
theorem marked_gadget_inlines :
    ToCirc.inlineCalls
      [{ name := "!rev!g", params := ["k"], body := .frameP [⟨.var "k", .x, .q⟩] }]
      2 (.call "!rev!g" [.lit 2] MapExpr.idM) = .frameP [⟨.lit 2, .x, .q⟩] := by rfl

#verify_clean FormalRV.QParamPPM.freshScalar_not_mem
#verify_clean FormalRV.QParamPPM.underBinder_avoids
#verify_clean FormalRV.QParamPPM.nested_call_placement
#verify_clean FormalRV.QParamPPM.symbolic_shift_inlines
#verify_clean FormalRV.QParamPPM.nested_shadowing
#verify_clean FormalRV.QParamPPM.loop_bound_scope
#verify_clean FormalRV.QParamPPM.descending_capture
#verify_clean FormalRV.QParamPPM.existing_fresh_name
#verify_clean FormalRV.QParamPPM.nested_inlining
#verify_clean FormalRV.QParamPPM.marked_gadget_inlines

end FormalRV.QParamPPM
