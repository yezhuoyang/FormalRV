import FormalRV.Audit.SharedGadgets.Semantic.Lookup.HoarePhaseTablePacking
import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain
import FormalRV.Audit.GidneyEkera2021.Semantic.Arithmetic.PhaseProducts.PowerProduct

/-!
# The source phase-table defines, evaluated

This module evaluates the source definitions `gePhaseCoeff` and `gePhaseWord` through the QParamSpec
evaluator and connects them to the finite table algebra. It pins their bodies to the parse
(`coefficient_lookup`, `word_lookup`), proves their values (`coefficient_value`, `word_value`), and
shows that equal source words give equal packed words (`word_eq_of_source_equality`).
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace FormalRV.Audit.GidneyEkera2021.HoarePhaseTableSource

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking

private def coefficientTerm : SExpr :=
  .mul (.app "bit" [.idx "T" (.add (.var "tOff") (.var "a")), .var "i"])
    (.app "ppSpec" [.var "w", .var "s", .var "a"])

private def coefficientBody : SExpr :=
  .mod (.sum "a" (.pow (.lit 2) (.var "w")) coefficientTerm) (.lit 2)

private def wordTerm : SExpr :=
  .mul (.app "gePhaseCoeff" [.var "w", .var "tOff", .var "i",
    .add (.var "lo") (.mul (.pow (.lit 2) (.app "halfLo" [.var "w"])) (.var "hi"))])
    (.pow (.lit 2) (.var "hi"))

private def wordBody : SExpr :=
  .sum "hi" (.pow (.lit 2) (.app "halfHi" [.var "w"])) wordTerm

/-- The coefficient body and argument order are pinned to the parsed source. -/
theorem coefficient_lookup : geDefs.find? (fun p => p.1 == "gePhaseCoeff") =
    some ("gePhaseCoeff", { params := ["w", "tOff", "i", "s"], body := coefficientBody }) := rfl

/-- The packed-word body is pinned to the parsed source, including both half widths. -/
theorem word_lookup : geDefs.find? (fun p => p.1 == "gePhaseWord") =
    some ("gePhaseWord", { params := ["w", "tOff", "i", "lo"], body := wordBody }) := rfl

/-- The existing power-product evaluator proof, exposed at arbitrary argument
expressions so callers do not need the callee's internal variable names. -/
theorem ppSpec_value_args (F : Nat) (c : Ctx) (K A S : SExpr) (k a s : Nat)
    (hk : SExpr.evalF geDefs (F + 1) c K = (k : ℂ))
    (ha : SExpr.evalF geDefs (F + 1) c A = (a : ℂ))
    (hs : SExpr.evalF geDefs (F + 1) c S = (s : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (.app "ppSpec" [K, A, S]) = (ppProd a s k : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 2) c (.app "ppSpec" [K, A, S]) =
      SExpr.evalF geDefs (F + 1)
        { c with vars := [("k", SExpr.evalF geDefs (F + 1) c K),
          ("a", SExpr.evalF geDefs (F + 1) c A),
          ("S", SExpr.evalF geDefs (F + 1) c S)] ++ c.vars } ppSpecBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [ge_ppSpec_lookup]
    rfl
  rw [hunf, hk, ha, hs]
  let c' : Ctx := { c with vars := [("k", (k : ℂ)), ("a", (a : ℂ)), ("S", (s : ℂ))] ++ c.vars }
  change SExpr.evalF geDefs (F + 1) c' ppSpecBody = _
  rw [ppSpecBody, valN_prod geDefs (F + 1) c' "j" (.var "k") _ k
    (fun j => ppFactor a s j) (valN_var _ _ _ _ _ rfl) ?_, foldl_ppFactor]
  intro j hj
  apply ge_ppFactor_value F (c'.withVar "j" (j : ℂ)) a s j <;>
    exact valN_var _ _ _ _ _ (by simp [c', Ctx.withVar, Ctx.lookupVar])

/-- Source coefficient evaluation needs a constant amount of application fuel;
its bounded sum does not recurse through a fuel-truncated table definition. -/
theorem coefficient_value (F : Nat) (c : Ctx) (WE TE IE SE : SExpr) (w tOff i s : Nat)
    (T : Nat → Nat)
    (hw : SExpr.evalF geDefs (F + 2) c WE = (w : ℂ))
    (ht : SExpr.evalF geDefs (F + 2) c TE = (tOff : ℂ))
    (hi : SExpr.evalF geDefs (F + 2) c IE = (i : ℂ))
    (hs : SExpr.evalF geDefs (F + 2) c SE = (s : ℂ))
    (hT : ∀ a, a < 2 ^ w → c.lookupArr "T" (tOff + a) = (T (tOff + a) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (.app "gePhaseCoeff" [WE, TE, IE, SE]) =
      (phaseCoeffN w (fun a => bitN (T (tOff + a)) i) s : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 3) c (.app "gePhaseCoeff" [WE, TE, IE, SE]) =
      SExpr.evalF geDefs (F + 2)
        { c with vars := [("w", SExpr.evalF geDefs (F + 2) c WE),
          ("tOff", SExpr.evalF geDefs (F + 2) c TE),
          ("i", SExpr.evalF geDefs (F + 2) c IE),
          ("s", SExpr.evalF geDefs (F + 2) c SE)] ++ c.vars } coefficientBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [coefficient_lookup]
    rfl
  rw [hunf, hw, ht, hi, hs]
  let c' : Ctx := { c with vars := [("w", (w : ℂ)), ("tOff", (tOff : ℂ)),
    ("i", (i : ℂ)), ("s", (s : ℂ))] ++ c.vars }
  change SExpr.evalF geDefs (F + 2) c' coefficientBody = _
  unfold coefficientBody phaseCoeffN
  apply valN_mod geDefs (F + 2) c' _ _ _ 2 _ (evalF_lit_any _ _ _ _) (by decide)
  have hsum := valN_sum geDefs (F + 2) c' "a" (.pow (.lit 2) (.var "w")) coefficientTerm (2 ^ w)
    (fun a => bitN (T (tOff + a)) i * ppProd s a w)
    (valN_pow _ _ _ _ _ 2 w (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ rfl))
  apply Eq.trans (hsum ?_)
  · rw [foldl_range_add_eq_sum]
  · intro a ha
    let ca : Ctx := c'.withVar "a" (a : ℂ)
    change SExpr.evalF geDefs (F + 2) ca _ = _
    apply evalF_mul_nat geDefs (F + 2) ca _ _ _ _
    · apply bit_value_gen geDefs ge_bit_lookup (F + 1) ca _ _ (T (tOff + a)) i
      · rw [evalF_idx_any]
        have hadd : SExpr.evalF geDefs (F + 1) ca (.add (.var "tOff") (.var "a")) =
            ((tOff + a : Nat) : ℂ) :=
          evalF_add_nat _ _ _ _ _ tOff a
            (valN_var _ _ _ _ _ (by simp [ca, c', Ctx.withVar, Ctx.lookupVar]))
            (valN_var _ _ _ _ _ (by simp [ca, Ctx.withVar, Ctx.lookupVar]))
        rw [valN_toN hadd]
        exact hT a ha
      · exact valN_var _ _ _ _ _ (by simp [ca, c', Ctx.withVar, Ctx.lookupVar])
    · apply ppSpec_value_args F ca _ _ _ w s a <;>
        exact valN_var _ _ _ _ _ (by simp [ca, c', Ctx.withVar, Ctx.lookupVar])

/-- The actual packed source word is the arithmetic word used by the proved
masked-grid parity theorem. Four application levels suffice for every width. -/
theorem word_value (F : Nat) (c : Ctx) (WE TE IE LE : SExpr) (w tOff i lo : Nat)
    (T : Nat → Nat)
    (hw : SExpr.evalF geDefs (F + 3) c WE = (w : ℂ))
    (ht : SExpr.evalF geDefs (F + 3) c TE = (tOff : ℂ))
    (hi : SExpr.evalF geDefs (F + 3) c IE = (i : ℂ))
    (hl : SExpr.evalF geDefs (F + 3) c LE = (lo : ℂ))
    (hT : ∀ a, a < 2 ^ w → c.lookupArr "T" (tOff + a) = (T (tOff + a) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE]) =
      (phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE]) =
      SExpr.evalF geDefs (F + 3)
        { c with vars := [("w", SExpr.evalF geDefs (F + 3) c WE),
          ("tOff", SExpr.evalF geDefs (F + 3) c TE),
          ("i", SExpr.evalF geDefs (F + 3) c IE),
          ("lo", SExpr.evalF geDefs (F + 3) c LE)] ++ c.vars } wordBody := by
    conv_lhs => rw [SExpr.evalF]
    rw [word_lookup]
    rfl
  rw [hunf, hw, ht, hi, hl]
  let c' : Ctx := { c with vars := [("w", (w : ℂ)), ("tOff", (tOff : ℂ)),
    ("i", (i : ℂ)), ("lo", (lo : ℂ))] ++ c.vars }
  change SExpr.evalF geDefs (F + 3) c' wordBody = _
  have hsplit : w / 2 + (w - w / 2) = w := Nat.add_sub_of_le (Nat.div_le_self w 2)
  unfold wordBody phaseWordN
  rw [hsplit]
  have hsum := valN_sum geDefs (F + 3) c' "hi" (.pow (.lit 2) (.app "halfHi" [.var "w"])) wordTerm
    (2 ^ (w - w / 2))
    (fun j => phaseCoeffN w (fun a => bitN (T (tOff + a)) i) (lo + 2 ^ (w / 2) * j) * 2 ^ j)
    (valN_pow _ _ _ _ _ 2 (w - w / 2) (evalF_lit_any _ _ _ _)
      (ResourceProof.halfHi_value (F + 2) c' (.var "w") w (valN_var _ _ _ _ _ rfl)))
  apply Eq.trans (hsum ?_)
  · rw [foldl_range_add_eq_sum]
  · intro j hj
    let cj : Ctx := c'.withVar "hi" (j : ℂ)
    change SExpr.evalF geDefs (F + 3) cj _ = _
    apply evalF_mul_nat geDefs (F + 3) cj _ _ _ _
    · apply coefficient_value F cj _ _ _ _ w tOff i (lo + 2 ^ (w / 2) * j) T
      · exact valN_var _ _ _ _ _ (by simp [cj, c', Ctx.withVar, Ctx.lookupVar])
      · exact valN_var _ _ _ _ _ (by simp [cj, c', Ctx.withVar, Ctx.lookupVar])
      · exact valN_var _ _ _ _ _ (by simp [cj, c', Ctx.withVar, Ctx.lookupVar])
      · apply evalF_add_nat geDefs (F + 2) cj _ _ lo (2 ^ (w / 2) * j)
        · exact valN_var _ _ _ _ _ (by simp [cj, c', Ctx.withVar, Ctx.lookupVar])
        · exact evalF_mul_nat _ _ _ _ _ (2 ^ (w / 2)) j
            (valN_pow _ _ _ _ _ 2 (w / 2) (evalF_lit_any _ _ _ _)
              (ResourceProof.halfLo_value (F + 1) cj (.var "w") w
                (valN_var _ _ _ _ _ (by simp [cj, c', Ctx.withVar, Ctx.lookupVar]))))
            (valN_var _ _ _ _ _ (by simp [cj, Ctx.withVar, Ctx.lookupVar]))
      · exact hT
    · exact valN_pow _ _ _ _ _ 2 j (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simp [cj, Ctx.withVar, Ctx.lookupVar]))

/-- A source equality guard supplies the actual natural packed table entry.
Both arrays are tied to the same source context; the equality is not an assumed phase law. -/
theorem word_eq_of_source_equality (F : Nat) (c : Ctx)
    (OE WE TE IE LE : SExpr) (entry w tOff i lo : Nat) (T Tbar : Nat → Nat)
    (ho : SExpr.evalF geDefs (F + 4) c OE = (entry : ℂ))
    (hw : SExpr.evalF geDefs (F + 3) c WE = (w : ℂ))
    (ht : SExpr.evalF geDefs (F + 3) c TE = (tOff : ℂ))
    (hi : SExpr.evalF geDefs (F + 3) c IE = (i : ℂ))
    (hl : SExpr.evalF geDefs (F + 3) c LE = (lo : ℂ))
    (hT : ∀ a, a < 2 ^ w → c.lookupArr "T" (tOff + a) = (T (tOff + a) : ℂ))
    (hTbar : c.lookupArr "Tbar" entry = (Tbar entry : ℂ))
    (hguard : SProp'.holds geDefs (F + 4) c
      (.cmp .eq (.idx "Tbar" OE) (.app "gePhaseWord" [WE, TE, IE, LE]))) :
    Tbar entry = phaseWordN (w / 2) (w - w / 2) (fun a => bitN (T (tOff + a)) i) lo := by
  change toI (SExpr.evalF geDefs (F + 4) c (.idx "Tbar" OE)) =
    toI (SExpr.evalF geDefs (F + 4) c (.app "gePhaseWord" [WE, TE, IE, LE])) at hguard
  rw [word_value F c WE TE IE LE w tOff i lo T hw ht hi hl hT,
    evalF_idx_any, valN_toN ho, hTbar, toI_natCast, toI_natCast] at hguard
  exact_mod_cast hguard

#verify_clean coefficient_lookup
#verify_clean word_lookup
#verify_clean ppSpec_value_args
#verify_clean coefficient_value
#verify_clean word_value
#verify_clean word_eq_of_source_equality

end FormalRV.Audit.GidneyEkera2021.HoarePhaseTableSource
