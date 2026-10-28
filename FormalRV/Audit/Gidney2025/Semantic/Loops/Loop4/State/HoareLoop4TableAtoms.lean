import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop4.State.HoareLoop4TableLaws

/-!
# Numeric forms of the three fourth-loop table clauses

This module proves numeric equivalences for the three source table clauses, at arbitrary call contexts. The
lookup value is bounded by `Mtrunc(modN, shT) ≤ trunc` (the rows' own clause; `window_le`); `trunc` may be
`0`, where the source's `x % 0 = 0` agrees with the natural-number form (`srcMod_sub_self`). `lawRhs` and
`law_cmp_iff` read both table laws, `comparisonRhs` and `comparison_cmp_iff` the comparison clause, and
`ventAtom` and `vent_atom_iff` the vent atom.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.Gidney2025.HoareLoop4TableAtoms

open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareDlogTables (Tables)

/-- `(tr - x) % tr` in the source's convention (`% 0 = 0`) is the natural-number one. -/
theorem srcMod_sub_self (tr x : Nat) :
    HoareContributionValues.srcMod (tr - x) tr = (tr - x) % tr := by
  unfold HoareContributionValues.srcMod
  split
  · next h => subst h; simp
  · rfl

/-- A window value is at most a `trunc` at least `Mtrunc(N, t)`. -/
theorem window_le (T : Tables) (P N t w i j addr tr : Nat) (hM : N / 2 ^ t ≤ tr) :
    HoareContributionValues.windowContribution T P N t w i j addr ≤ tr := by
  have hle := HoareContributionValues.windowContribution_le T P N t w i j addr
  generalize N / 2 ^ t = M at hle hM
  omega

/-- the parsed right-hand side of both table laws -/
def lawRhs : SExpr := .mod (.sub (.pow (.lit 2) (.add (.var "f") (.lit 1)))
  (.mod (.sub (.var "trunc") (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"]))
    (.var "trunc"))) (.pow (.lit 2) (.add (.var "f") (.lit 1)))

/-- one cube's law at any context binding the step's names, read numerically -/
theorem law_cmp_iff (F : Nat) (cc : Ctx) (w f tr i j addr tOff' : Nat) (tanf : Nat → Nat)
    (ht : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ)) (te : SExpr)
    (hte : ∀ fl, SExpr.evalF gDefs fl cc te = (tOff' : ℂ))
    (hw : ∀ fl, SExpr.evalF gDefs fl cc (.var "w4") = (w : ℂ))
    (hf : ∀ fl, SExpr.evalF gDefs fl cc (.var "f") = (f : ℂ))
    (htr : ∀ fl, SExpr.evalF gDefs fl cc (.var "trunc") = (tr : ℂ))
    (hi : ∀ fl, SExpr.evalF gDefs fl cc (.var "i") = (i : ℂ))
    (hj : ∀ fl, SExpr.evalF gDefs fl cc (.var "j") = (j : ℂ))
    (ha : ∀ fl, SExpr.evalF gDefs fl cc (.var "addr") = (addr : ℂ))
    (T : Tables) (hT : T.At cc) (P N t : Nat) (hP : cc.lookupVar "P" = (P : ℂ))
    (hN : cc.lookupVar "modN" = (N : ℂ)) (htt : cc.lookupVar "shT" = (t : ℂ))
    (hM : N / 2 ^ t ≤ tr) (htl : tr ≤ 2 ^ f) :
    SProp'.holds gDefs (F + AnfFold.anfFuel w (f + 1) (2 ^ w) + w + 8) cc
      (.cmp .eq (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1), te, .var "addr"])
        lawRhs) ↔
    AnfFold.anfFoldN tanf w (f + 1) tOff' addr (2 ^ w) =
      (2 ^ (f + 1) - ((tr - HoareContributionValues.windowContribution T P N t w i j addr) % tr)) %
        2 ^ (f + 1) := by
  unfold lawRhs
  set FL := F + AnfFold.anfFuel w (f + 1) (2 ^ w) + w + 8 with hFL
  have vw (fl : Nat) := evalF_add_nat gDefs fl cc _ _ f 1 (hf fl) (evalF_lit_any _ _ _ _)
  have hl := AnfFold.lookupVal_value_at tanf w (f + 1) tOff' addr (F + w + 6) cc ht _ _ _ _ hw vw
    hte ha
  have hf1 : F + w + 6 + AnfFold.anfFuel w (f + 1) (2 ^ w) + 2 = FL := by rw [hFL]; omega
  rw [hf1] at hl
  have hi' := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel w (f + 1) (2 ^ w) + 3) cc (.var "w4") (.var "i") (.var "j") (.var "addr")
    w i j addr T hT P N t hP hN htt (hw _) (hi _) (hj _) (ha _)
  have hf2 : F + AnfFold.anfFuel w (f + 1) (2 ^ w) + 3 + w + 5 = FL := by rw [hFL]; omega
  rw [hf2] at hi'
  have hsub1 := window_le T P N t w i j addr tr hM
  set x := HoareContributionValues.windowContribution T P N t w i j addr with hx_def
  have hsub2 : (tr - x) % tr ≤ 2 ^ (f + 1) := by
    have : 2 ^ f ≤ 2 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    rcases Nat.eq_zero_or_pos tr with h0 | hp
    · subst h0; simp
    · have := Nat.mod_lt (tr - x) hp
      omega
  have hin : SExpr.evalF gDefs FL cc (.mod (.sub (.var "trunc")
      (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"])) (.var "trunc")) =
      (((tr - x) % tr : Nat) : ℂ) := by
    rw [HoareContributionValues.valN_srcMod _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (htr _) hi' hsub1) (htr _), srcMod_sub_self]
  have hr' := valN_mod gDefs FL cc _ _ _ _
    (valN_sub _ _ _ _ _ _ _ (valN_pow _ _ _ _ _ 2 (f + 1) (evalF_lit_any _ _ _ _) (vw _))
      hin hsub2)
    (valN_pow _ _ _ _ _ 2 (f + 1) (evalF_lit_any _ _ _ _) (vw _)) (Nat.two_pow_pos _)
  show toI (SExpr.evalF gDefs FL cc _) = toI (SExpr.evalF gDefs FL cc _) ↔ _
  rw [hl, hr', toI_natCast, toI_natCast]
  exact Nat.cast_inj

def comparisonRhs : SExpr := .sub (.pow (.lit 2) (.add (.var "f") (.lit 1)))
  (.sub (.var "trunc") (.mod (.sub (.var "trunc")
    (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"])) (.var "trunc")))

theorem comparison_cmp_iff (F : Nat) (cc : Ctx) (w f tr i j addr tOff' : Nat) (tanf : Nat → Nat)
    (ht : ∀ n, cc.lookupArr "Tanf" n = (tanf n : ℂ)) (te : SExpr)
    (hte : ∀ fl, SExpr.evalF gDefs fl cc te = (tOff' : ℂ))
    (hw : ∀ fl, SExpr.evalF gDefs fl cc (.var "w4") = (w : ℂ))
    (hf : ∀ fl, SExpr.evalF gDefs fl cc (.var "f") = (f : ℂ))
    (htr : ∀ fl, SExpr.evalF gDefs fl cc (.var "trunc") = (tr : ℂ))
    (hi : ∀ fl, SExpr.evalF gDefs fl cc (.var "i") = (i : ℂ))
    (hj : ∀ fl, SExpr.evalF gDefs fl cc (.var "j") = (j : ℂ))
    (ha : ∀ fl, SExpr.evalF gDefs fl cc (.var "addr") = (addr : ℂ))
    (T : Tables) (hT : T.At cc) (P N t : Nat) (hP : cc.lookupVar "P" = (P : ℂ))
    (hN : cc.lookupVar "modN" = (N : ℂ)) (htt : cc.lookupVar "shT" = (t : ℂ))
    (hM : N / 2 ^ t ≤ tr) (htl : tr ≤ 2 ^ f) :
    SProp'.holds gDefs (F + AnfFold.anfFuel w (f + 1) (2 ^ w) + w + 8) cc
      (.cmp .eq (.app "lookupVal" [.var "w4", .add (.var "f") (.lit 1), te, .var "addr"])
        comparisonRhs) ↔
    AnfFold.anfFoldN tanf w (f + 1) tOff' addr (2 ^ w) =
      2 ^ (f + 1) - (tr - (tr -
        HoareContributionValues.windowContribution T P N t w i j addr) % tr) := by
  unfold comparisonRhs
  set FL := F + AnfFold.anfFuel w (f + 1) (2 ^ w) + w + 8 with hFL
  have vw (fl : Nat) := evalF_add_nat gDefs fl cc _ _ f 1 (hf fl) (evalF_lit_any _ _ _ _)
  have hl := AnfFold.lookupVal_value_at tanf w (f + 1) tOff' addr (F + w + 6) cc ht _ _ _ _ hw vw
    hte ha
  have hf1 : F + w + 6 + AnfFold.anfFuel w (f + 1) (2 ^ w) + 2 = FL := by rw [hFL]; omega
  rw [hf1] at hl
  have hi' := HoareContributionValues.lookup4_app_value
    (F + AnfFold.anfFuel w (f + 1) (2 ^ w) + 3) cc (.var "w4") (.var "i") (.var "j") (.var "addr")
    w i j addr T hT P N t hP hN htt (hw _) (hi _) (hj _) (ha _)
  have hf2 : F + AnfFold.anfFuel w (f + 1) (2 ^ w) + 3 + w + 5 = FL := by rw [hFL]; omega
  rw [hf2] at hi'
  have hsub1 := window_le T P N t w i j addr tr hM
  set x := HoareContributionValues.windowContribution T P N t w i j addr with hx_def
  have hmod : (tr - x) % tr ≤ tr := by
    rcases Nat.eq_zero_or_pos tr with h0 | hp
    · subst h0; simp
    · exact (Nat.mod_lt _ hp).le
  have hpow : 2 ^ f ≤ 2 ^ (f + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hin : SExpr.evalF gDefs FL cc (.mod (.sub (.var "trunc")
      (.app "lookup4Val" [.var "w4", .var "i", .var "j", .var "addr"])) (.var "trunc")) =
      (((tr - x) % tr : Nat) : ℂ) := by
    rw [HoareContributionValues.valN_srcMod _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (htr _) hi' hsub1) (htr _), srcMod_sub_self]
  have hr' := valN_sub gDefs FL cc _ _ _ _
    (valN_pow _ _ _ _ _ 2 (f + 1) (evalF_lit_any _ _ _ _) (vw _))
    (valN_sub _ _ _ _ _ _ _ (htr _) hin hmod) (by omega)
  show toI (SExpr.evalF gDefs FL cc _) = toI (SExpr.evalF gDefs FL cc _) ↔ _
  rw [hl, hr', toI_natCast, toI_natCast]
  exact Nat.cast_inj

def ventAtom (cube : SExpr) : SProp' := .cmp .eq
  (.app "bit" [.idx "Tbar" (.add (.add (.mul cube (.lit 4096))
    (.mul (.var "b") (.pow (.lit 2) HoareLoop4TableLaws.halfExpr))) (.var "mL")), .var "mH"])
  (.app "bit" [.idx "Tanf" (.add (.add cube (.var "mL"))
    (.mul (.pow (.lit 2) HoareLoop4TableLaws.halfExpr) (.var "mH"))), .var "b"])

theorem vent_atom_iff (F : Nat) (c : Ctx) (w off b lo hi : Nat) (tanf tb : Nat → Nat)
    (ht : ∀ n, c.lookupArr "Tanf" n = (tanf n : ℂ))
    (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (te : SExpr)
    (hte : SExpr.evalF gDefs F c te = (off : ℂ))
    (hw : SExpr.evalF gDefs F c (.var "w4") = (w : ℂ))
    (vb : SExpr.evalF gDefs F c (.var "b") = (b : ℂ))
    (vl : SExpr.evalF gDefs F c (.var "mL") = (lo : ℂ))
    (vh : SExpr.evalF gDefs F c (.var "mH") = (hi : ℂ)) :
    SProp'.holds gDefs (F + 1) c (ventAtom te) ↔
      (tb (off * 4096 + b * 2 ^ (w / 2) + lo)).testBit hi =
        (tanf (off + lo + 2 ^ (w / 2) * hi)).testBit b := by
  have vhalf : SExpr.evalF gDefs F c HoareLoop4TableLaws.halfExpr = ((w / 2 : Nat) : ℂ) :=
    valN_fdiv _ _ _ _ _ _ _ hw (evalF_lit_any _ _ _ _) (by decide)
  have vph := valN_pow gDefs F c (.lit 2) HoareLoop4TableLaws.halfExpr 2 (w / 2)
    (evalF_lit_any _ _ _ _) vhalf
  have viB := evalF_add_nat gDefs F c _ _ (off * 4096 + b * 2 ^ (w / 2)) lo
    (evalF_add_nat _ _ _ _ _ _ _ (evalF_mul_nat _ _ _ _ _ _ _ hte (evalF_lit_any _ _ _ _))
      (evalF_mul_nat _ _ _ _ _ _ _ vb vph)) vl
  have viA := evalF_add_nat gDefs F c _ _ (off + lo) (2 ^ (w / 2) * hi)
    (evalF_add_nat _ _ _ _ _ _ _ hte vl) (evalF_mul_nat _ _ _ _ _ _ _ vph vh)
  have vB := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tbar" _) (.var "mH") (tb (off * 4096 + b * 2 ^ (w / 2) + lo)) hi
    (by rw [evalF_idx_any, viB, toN_natCast]; exact hb _) vh
  have vA := bit_value_gen gDefs SubmaskPP.g_bit_lookup_at F c
    (.idx "Tanf" _) (.var "b") (tanf (off + lo + 2 ^ (w / 2) * hi)) b
    (by rw [evalF_idx_any, viA, toN_natCast]; exact ht _) vb
  change toI (SExpr.evalF gDefs (F + 1) c _) = toI (SExpr.evalF gDefs (F + 1) c _) ↔ _
  rw [vB, vA, toI_natCast, toI_natCast]
  unfold bitN
  cases hB : (tb (off * 4096 + b * 2 ^ (w / 2) + lo)).testBit hi <;>
    cases hA : (tanf (off + lo + 2 ^ (w / 2) * hi)).testBit b <;> simp_all

#verify_clean srcMod_sub_self
#verify_clean window_le
#verify_clean law_cmp_iff
#verify_clean comparison_cmp_iff
#verify_clean vent_atom_iff

end FormalRV.Audit.Gidney2025.HoareLoop4TableAtoms
