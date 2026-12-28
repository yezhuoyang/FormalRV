import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Chain.PhaseupChain

/-!
# The GE2021 composition chain, root to modular exponentiation

This module carries the composition chain of the GE2021 resource proofs (§19-§23):

- §19 `ge2021Unlookup`, the root of the chain: five calls, right-nested, with its column
  `ge2021Unlookup_R_count_parsed_holds`;
- §20 `gLaRunwayAt`, the lookup-addition and the first column over two tables
  (`gLaRunwayAt_R_count_parsed_holds`);
- §21 `gLaRwAtLoaded`, pure composition;
- §22 `gMultiplyAddRwLoaded`, the Σ-fold: a loop whose cell is a call with a moving argument;
- §23 `gModExpIdealLoaded`, the modular-exponentiation chain, with its `define` pins, cost witnesses
  and parse pin (`gModExpIdealLoaded_resource_is_the_parse`).

§21-§23 give concrete resource examples and negative controls (for example
`gModExpIdealLoaded_sees_the_table`); the parsed `_R_count_parsed_holds` columns of this module are
those of §19 and §20. The `Ctx`-general value lemmas each level needs are stated where they are
first needed (§19b, §20a) rather than hoisted, because each is proved by the `evalF` unfolding of
its own `define` and reads nothing else.

Its declarations that read no program are in
`FormalRV.Audit.SharedGadgets.Resource.Logical.Gadgets.Chain`.

`Chain.PhaseupChain` holds the first part of this development.
-/

open FormalRV.QParamSpec.BasisCostAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

open FormalRV.Audit.SharedGadgets.ResourceProof
open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)

/-! ### §20a The `Ctx`-general value lemmas §15 and §11 could not supply -/

/-- The unfold rule for a six-parameter `define`, used for `cliffLookupAdd`. -/
theorem evalF_app6_unfold (nm p1 p2 p3 p4 p5 p6 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

theorem toffQROM_value_gen (F : Nat) (c : Ctx) (D : SExpr) (dv : Nat)
    (hD : SExpr.evalF geDefs F c D = ((dv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "toffQROM" [D]) = ((2 ^ dv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffQROM" "d" _ toffQROM_lookup F c D, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs F c1 "d" dv l1) (evalF_lit_any geDefs F c1 1)

theorem measQROM_value_gen (F : Nat) (c : Ctx) (D : SExpr) (dv : Nat)
    (hD : SExpr.evalF geDefs F c D = ((dv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "measQROM" [D]) = ((2 ^ dv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "measQROM" "d" _ measQROM_lookup F c D, hD]
  set c1 : Ctx := { c with vars := ("d", ((dv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
    (evalF_pow_two_var geDefs F c1 "d" dv l1) (evalF_lit_any geDefs F c1 1)

/-- **§15's `cliffQROM_value`, at an arbitrary `Ctx` and arbitrary arguments.**  The `base`
argument is a literal `0` at every call site inside `gLaRunwayAt`, which a `geCtxQ`-pinned lemma
cannot express. -/
theorem cliffQROM_value_gen (F : Nat) (c : Ctx) (D WE BE TOE : SExpr)
    (dv Wv base tOffv : Nat) (tb : Nat → Nat)
    (hD : SExpr.evalF geDefs (F + 2) c D = ((dv : ℕ) : ℂ))
    (hW : SExpr.evalF geDefs (F + 2) c WE = ((Wv : ℕ) : ℂ))
    (hB : SExpr.evalF geDefs (F + 2) c BE = ((base : ℕ) : ℂ))
    (hTO : SExpr.evalF geDefs (F + 2) c TOE = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "T" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "cliffQROM" [D, WE, BE, TOE])
      = ((7 * (2 ^ dv - 1) + qromLeafSum Wv tOffv tb base dv : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "cliffQROM" "d" "W" "base" "tOff" _ cliffQROM_lookup (F + 2) c D WE BE TOE,
      hD, hW, hB, hTO]
  set c1 : Ctx :=
    { c with vars := ("d", ((dv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: ("base", ((base : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "d" = ((dv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "base" = ((base : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "T" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  have hleft : SExpr.evalF geDefs (F + 2) c1
      (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      = ((7 * (2 ^ dv - 1) : ℕ) : ℂ) :=
    evalF_mul_nat geDefs (F + 2) c1 _ _ 7 (2 ^ dv - 1) (evalF_lit_any geDefs (F + 2) c1 7)
      (evalF_sub_nat geDefs (F + 2) c1 _ _ (2 ^ dv) 1 Nat.one_le_two_pow
        (evalF_pow_two_var geDefs (F + 2) c1 "d" dv l1) (evalF_lit_any geDefs (F + 2) c1 1))
  have hright : SExpr.evalF geDefs (F + 2) c1
      (.sum "a" (.pow (.lit 2) (.var "d"))
        (.sum "j" (.var "W")
          (.app "bit" [.idx "T" (.add (.add (.var "tOff") (.var "base")) (.var "a")), .var "j"])))
      = ((qromLeafSum Wv tOffv tb base dv : ℕ) : ℂ) := by
    refine (evalF_sum_nat geDefs (F + 2) c1 "a" (.pow (.lit 2) (.var "d")) _ (2 ^ dv)
        (fun a => popW Wv (tb (tOffv + base + a))) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs (F + 2) c1 "d" dv l1]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro a _
      set c2 : Ctx := c1.withVar "a" ((a : ℕ) : ℂ) with hc2
      have m2 : c2.lookupVar "W" = ((Wv : ℕ) : ℂ) := by
        have h : c2.lookupVar "W" = c1.lookupVar "W" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l2]
      have m3 : c2.lookupVar "base" = ((base : ℕ) : ℂ) := by
        have h : c2.lookupVar "base" = c1.lookupVar "base" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l3]
      have m4 : c2.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
        have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, l4]
      have ma : c2.lookupVar "a" = ((a : ℕ) : ℂ) := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have marr : ∀ i, c2.lookupArr "T" i = ((tb i : ℕ) : ℂ) := by
        intro i; rw [hc2]; show c1.lookupArr "T" i = _; exact larr i
      refine (evalF_sum_nat geDefs (F + 2) c2 "j" (.var "W") _ Wv
          (fun j => if (tb (tOffv + base + a)).testBit j then 1 else 0) ?_ ?_).trans ?_
      · rw [evalF_var_any, m2]
        simp only [toN, toI_natCast, Int.toNat_natCast]
      · intro i _
        set c3 : Ctx := c2.withVar "j" ((i : ℕ) : ℂ) with hc3
        have n3 : c3.lookupVar "j" = ((i : ℕ) : ℂ) := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        have nT : c3.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
          have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m4]
        have nB : c3.lookupVar "base" = ((base : ℕ) : ℂ) := by
          have h : c3.lookupVar "base" = c2.lookupVar "base" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, m3]
        have nA : c3.lookupVar "a" = ((a : ℕ) : ℂ) := by
          have h : c3.lookupVar "a" = c2.lookupVar "a" := by
            rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
          rw [h, ma]
        have narr : ∀ u, c3.lookupArr "T" u = ((tb u : ℕ) : ℂ) := by
          intro u; rw [hc3]; show c2.lookupArr "T" u = _; exact marr u
        refine evalF_bit_call (F + 1) c3 _ _ (tb (tOffv + base + a)) i ?_ ?_
        · rw [evalF_idx_any]
          have hidx : SExpr.evalF geDefs (F + 1) c3
              (.add (.add (.var "tOff") (.var "base")) (.var "a"))
              = ((tOffv + base + a : ℕ) : ℂ) :=
            evalF_add_nat geDefs (F + 1) c3 _ _ (tOffv + base) a
              (evalF_add_nat geDefs (F + 1) c3 _ _ tOffv base
                (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nB))
              (by rw [evalF_var_any]; exact nA)
          rw [hidx]
          simp only [toN, toI_natCast, Int.toNat_natCast]
          exact narr (tOffv + base + a)
        · rw [evalF_var_any]; exact n3
      · rw [list_map_sum_range]; rfl
    · rw [list_map_sum_range]; rfl
  exact evalF_add_nat geDefs (F + 2) c1 _ _ (7 * (2 ^ dv - 1))
    (qromLeafSum Wv tOffv tb base dv) hleft hright

/-- **§11's `runwayAdd_value`, `Ctx`-general.**  Same "one proof, two keys" parametricity in
`(nm, rn, coef)` — `toffRunwayAdd` at `coef = 2`, `cliffRunwayAdd` at `coef = 4`. -/
theorem runwayAdd_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g) (nm rn : String) (coef : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "gSep", "pieceLen"],
                    body := SExpr.mul (.app "pieceCount" [.var "bits", .var "gSep"])
                                      (.app rn [.var "pieceLen"]) }))
    (hrn : geDefs.find? (fun q => q.1 == rn)
      = some (rn, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app nm [BE, GE, PE])
      = ((((b + g - 1) / g) * (coef * p) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold nm "bits" "gSep" "pieceLen" _ hlk (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, m1, m2]
    set c3 : Ctx :=
      { c2 with vars := ("x", ((b : ℕ) : ℂ)) :: ("y", ((g : ℕ) : ℂ)) :: c2.vars } with hc3
    have n1 : c3.lookupVar "x" = ((b : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    have n2 : c3.lookupVar "y" = ((g : ℕ) : ℂ) := by simp [hc3, Ctx.lookupVar]
    exact evalF_fdiv_nat geDefs F c3 _ _ (b + g - 1) g
      (evalF_sub_nat geDefs F c3 _ _ (b + g) 1 hbg
        (evalF_add_nat geDefs F c3 _ _ b g
          (by rw [evalF_var_any]; exact n1) (by rw [evalF_var_any]; exact n2))
        (evalF_lit_any geDefs F c3 1))
      (by rw [evalF_var_any]; exact n2)
  have hrel : SExpr.evalF geDefs (F + 2) c1 (.app rn [.var "pieceLen"])
      = ((coef * p : ℕ) : ℂ) := by
    rw [evalF_app1_unfold rn "n" _ hrn (F + 1) c1 (.var "pieceLen")]
    rw [evalF_var_any, l3]
    set c4 : Ctx := { c1 with vars := ("n", ((p : ℕ) : ℂ)) :: c1.vars } with hc4
    have k1 : c4.lookupVar "n" = ((p : ℕ) : ℂ) := by simp [hc4, Ctx.lookupVar]
    exact evalF_mul_nat geDefs (F + 1) c4 _ _ coef p (evalF_lit_any geDefs (F + 1) c4 coef)
      (by rw [evalF_var_any]; exact k1)
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (coef * p) hpc hrel

/-! ### §20b The `define`s `toffLookupAdd`, `cliffLookupAdd` and `measLookupAdd` -/

theorem toffLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "toffLookupAdd")
      = some ("toffLookupAdd",
              { params := ["w", "bits", "gSep", "pieceLen"],
                body := SExpr.add
                          (.add (.app "toffQROM" [.var "w"])
                                (.app "toffRunwayAdd"
                                  [.var "bits", .var "gSep", .var "pieceLen"]))
                          (.app "toffPhaseup" [.var "w"]) }) := rfl

theorem cliffLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "cliffLookupAdd")
      = some ("cliffLookupAdd",
              { params := ["w", "W", "bits", "gSep", "pieceLen", "tOff"],
                body := SExpr.add
                          (.add (.app "cliffQROM"
                                  [.var "w", .var "W", .lit 0, .var "tOff"])
                                (.app "cliffRunwayAdd"
                                  [.var "bits", .var "gSep", .var "pieceLen"]))
                          (.app "cliffUnlookup"
                            [.var "W", .var "w", .var "tOff"]) }) := rfl

theorem measLookupAdd_lookup :
    geDefs.find? (fun p => p.1 == "measLookupAdd")
      = some ("measLookupAdd",
              { params := ["w", "W"],
                body := SExpr.add (.app "measQROM" [.var "w"])
                                  (.app "measUnlookup" [.var "W", .var "w"]) }) := rfl

theorem toffLookupAdd_value (F : Nat) (c : Ctx) (WE BE GE PE : SExpr) (wv b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "toffLookupAdd" [WE, BE, GE, PE])
      = ((toffLookupAddN wv b g p : ℕ) : ℂ) := by
  rw [evalF_app4_unfold "toffLookupAdd" "w" "bits" "gSep" "pieceLen" _ toffLookupAdd_lookup
        (F + 3) c WE BE GE PE, hw (F + 3), hB (F + 3), hG (F + 3), hP (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _
    ((2 ^ wv - 1) + ((b + g - 1) / g) * (2 * p)) (toffPhaseupN wv)
    (evalF_add_nat geDefs (F + 3) c1 _ _ (2 ^ wv - 1) (((b + g - 1) / g) * (2 * p))
      (toffQROM_value_gen (F + 2) c1 _ wv (lw (F + 2)))
      (runwayAdd_value_gen F c1 _ _ _ b g p hbg "toffRunwayAdd" "toffRelocAdder" 2
        toffRunwayAdd_lookup toffRelocAdder_lookup lb lg lp))
    (toffPhaseup_value F c1 _ wv lw)

theorem cliffLookupAdd_value (F : Nat) (c : Ctx) (WE WWE BE GE PE TOE : SExpr)
    (wv Wv b g p tOffv : Nat) (tT : Nat → Nat) (hbg : 1 ≤ b + g)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hWW : ∀ f, SExpr.evalF geDefs f c WWE = ((Wv : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TOE = ((tOffv : ℕ) : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffLookupAdd" [WE, WWE, BE, GE, PE, TOE])
      = ((cliffLookupAddN wv Wv b g p tOffv tT : ℕ) : ℂ) := by
  rw [evalF_app6_unfold "cliffLookupAdd" "w" "W" "bits" "gSep" "pieceLen" "tOff" _
        cliffLookupAdd_lookup (F + 5) c WE WWE BE GE PE TOE,
      hw (F + 5), hWW (F + 5), hB (F + 5), hG (F + 5), hP (F + 5), hTO (F + 5)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ))
                      :: ("gSep", ((g : ℕ) : ℂ)) :: ("pieceLen", ((p : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lWW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lt : ∀ f, SExpr.evalF geDefs f c1 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larrT : ∀ j, c1.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrT j
  exact evalF_add_nat geDefs (F + 5) c1 _ _
    ((7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p))
    (cliffUnlookN Wv wv)
    (evalF_add_nat geDefs (F + 5) c1 _ _
      (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) (((b + g - 1) / g) * (4 * p))
      (cliffQROM_value_gen (F + 2) c1 _ _ _ _ wv Wv 0 tOffv tT (lw (F + 4)) (lWW (F + 4))
        (evalF_lit_any geDefs (F + 4) c1 0) (lt (F + 4)) larrT)
      (runwayAdd_value_gen (F + 2) c1 _ _ _ b g p hbg "cliffRunwayAdd" "cliffRelocAdder" 4
        cliffRunwayAdd_lookup cliffRelocAdder_lookup lb lg lp))
    (cliffUnlookup_value F c1 _ _ _ Wv wv lWW lw)

theorem measLookupAdd_value (F : Nat) (c : Ctx) (WE WWE : SExpr) (wv Wv : Nat)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hWW : ∀ f, SExpr.evalF geDefs f c WWE = ((Wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "measLookupAdd" [WE, WWE])
      = ((measLookupAddN wv Wv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "measLookupAdd" "w" "W" _ measLookupAdd_lookup (F + 3) c WE WWE,
      hw (F + 3), hWW (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("w", ((wv : ℕ) : ℂ)) :: ("W", ((Wv : ℕ) : ℂ)) :: c.vars } with hc1
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lWW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 3) c1 _ _ (2 ^ wv - 1) (measUnlookN Wv wv)
    (measQROM_value_gen (F + 2) c1 _ wv (lw (F + 2)))
    (measUnlookup_value F c1 _ _ Wv wv lWW lw)

/-! ### §20c The circuit — three calls, right-nested -/

abbrev laRunwayBody (WE WWE BITS GS PL AB NB PLo PHi RB OB CT TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "unaryQROMSegCoh"
      [WE, WWE, AB, NB, OB, .lit 1, GS, .add PL (.lit 1), CT, .lit 0, TO, CB]
      (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "gRunwayAdd" [BITS, GS, PL, RB, OB] (MapExpr.gen (.var "#i")))
      (Circ.call "ge2021Unlookup"
        [WWE, OB, .lit 1, GS, .add PL (.lit 1), WE, AB, PLo, PHi, TO,
         .sub (.add CB (.pow (.lit 2) WE)) (.lit 1)] (MapExpr.gen (.var "#i"))))

theorem gLaRunwayAt_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gLaRunwayAt" = some d
      ∧ d.params = ["w", "W", "bits", "gSep", "pieceLen", "addrBase", "ancBase", "ppLow",
                    "ppHigh", "runBase", "outBase", "ctrl", "tOff", "cb"]
      ∧ d.body = laRunwayBody (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
                   (.var "addrBase") (.var "ancBase") (.var "ppLow") (.var "ppHigh")
                   (.var "runBase") (.var "outBase") (.var "ctrl") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def laRunwayCost (wv Wv b g p tOffv : Nat) (tT : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN wv b g p, toff := toffLookupAddN wv b g p,
    cliff := cliffLookupAddN wv Wv b g p tOffv tT, meas := measLookupAddN wv Wv }

/-- **The three-way `.seq`, priced.**  `hw2 : 2 ≤ wv` is inherited from §19's circuit
half; the spec half below carries no width hypothesis. -/
theorem gLaRunwayAt_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE obE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (wv Wv b g p tOffv : Nat)
    (hw : wE.eval eenv aenv = wv) (hW : WE.eval eenv aenv = Wv)
    (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hto : toE.eval eenv aenv = tOffv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 6 * wv + 20) eenv
        (Circ.call "gLaRunwayAt"
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, obE, ctE, toE, cbE] m)).costN? 0 lenv aenv
      = some (laRunwayCost wv Wv b g p tOffv tT) := by
  subst hw; subst hW; subst hb; subst hg; subst hp; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRunwayAt_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, obE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRunwayBody (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (nbE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (obE.eval eenv aenv))
          (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) :=
        by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19 + 1) eenv
    (Circ.call "gLaRunwayAt"
      [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, obE, ctE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19) eenv hfind
        [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, obE, ctE, toE, cbE] hm, hsub,
      show f + 6 * (wE.eval eenv aenv) + 19 = f + 6 * (wE.eval eenv aenv) + 18 + 1 from rfl,
      FormalRV.QParam.elab_seq,
      show f + 6 * (wE.eval eenv aenv) + 18 = f + 6 * (wE.eval eenv aenv) + 17 + 1 from rfl,
      FormalRV.QParam.elab_seq]
  have hq := unaryQROM_elab_cost (aenv := aenv) tT hTT (WE.eval eenv aenv)
    (wE.eval eenv aenv) 0 (toE.eval eenv aenv) (f + 4) eenv lenv
    (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
    (.lit (nbE.eval eenv aenv)) (.lit (obE.eval eenv aenv)) (.lit 1) (.lit (gE.eval eenv aenv))
    (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (ctE.eval eenv aenv)) (.lit 0) (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl rfl rfl rfl rfl
  rw [show f + 4 + 6 * (wE.eval eenv aenv) + 14 = f + 6 * (wE.eval eenv aenv) + 18 by ring] at hq
  have hu := ge2021Unlookup_elab_cost (aenv := aenv) eenv lenv
    (f + 6 * (wE.eval eenv aenv) + 1)
    (.lit (WE.eval eenv aenv)) (.lit (obE.eval eenv aenv)) (.lit 1) (.lit (gE.eval eenv aenv))
    (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
    (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
    (.sub (.add (.lit (cbE.eval eenv aenv)) (.pow (.lit 2) (.lit (wE.eval eenv aenv)))) (.lit 1))
    (MapExpr.gen (.var "#i")) rfl
    (WE.eval eenv aenv) (wE.eval eenv aenv) rfl rfl hw2
  rw [show f + 6 * (wE.eval eenv aenv) + 1 + 16
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hu
  have hr := gRunwayAdd_elab_cost (aenv := aenv) eenv lenv (f + 6 * (wE.eval eenv aenv) + 6)
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (rbE.eval eenv aenv)) (.lit (obE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl
    ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv) (pE.eval eenv aenv)
    rfl rfl
  rw [show f + 6 * (wE.eval eenv aenv) + 6 + 11
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hr
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hq
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hr hu)) ?_
  -- The one nonlinear identity, handed to `omega` as an atom relation rather than left to it.
  have hmul : (bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
        * (14 * pE.eval eenv aenv)
      = 7 * ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
              * (2 * pE.eval eenv aenv)) := by ring
  simp only [Option.some_inj, laRunwayCost, toffLookupAddN, cliffLookupAddN, measLookupAddN,
    qromCost, runwayAddCost, unlookCost, toffPhaseupN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  (and_intros <;> first | trivial | omega)

/-! ### §20d The context, the parse pin and the column -/

/-- Six names and **two** tables.  `ctxOf` alone would read both `Σ`s as `0`. -/
noncomputable def geCtxL (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("w", wv), ("W", Wv), ("bits", b), ("gSep", g), ("pieceLen", p),
                        ("tOff", tOffv)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxL_vars (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)),
       ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)), ("pieceLen", ((p : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem geCtxL_lookupT (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxL]

theorem geCtxL_lookupTbar (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxL dim wv Wv b g p tOffv tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxL]

theorem gLaRunwayAt_resource_is_the_parse :
    geLaRunwayReq.resource =
      [ (ResKey.toffoli,
         .app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .app "cliffLookupAdd"
           [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measLookupAdd" [.var "w", .var "W"]) ] := rfl

/-- **`gLaRunwayAt`'s `resource` column holds.**  All five declared keys are `specCostOK` keys.
`hbg : 1 ≤ bits + gSep` is `ceilDiv`'s ℕ-subtraction precondition, and the block's own
`requires 0 < gSep` is strictly stronger — it is carried, not added. -/
theorem gLaRunwayAt_R_count_parsed (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) :
    specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (laRunwayCost wv Wv b g p tOffv tT) := by
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "bits")
      = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lg : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "gSep")
      = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lp : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "pieceLen")
      = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxL dim wv Wv b g p tOffv tT tB) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxL_vars]
  have htoff : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "toffLookupAdd" [.var "w", .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN wv b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 _ _ _ _ _ wv b g p hbg lw lb lg lp
  have hcliff : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "cliffLookupAdd"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"])
      = ((cliffLookupAddN wv Wv b g p tOffv tT : ℕ) : ℂ) :=
    cliffLookupAdd_value 58 _ _ _ _ _ _ _ wv Wv b g p tOffv tT hbg lw lW lb lg lp lt
      (geCtxL_lookupT dim wv Wv b g p tOffv tT tB)
  have hmeas : SExpr.evalF geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (SExpr.app "measLookupAdd" [.var "w", .var "W"])
      = ((measLookupAddN wv Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 _ _ _ wv Wv lw lW
  intro key val hmem
  rw [gLaRunwayAt_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLookupAddN wv b g p) htoff
  · refine toI_of_natCast_eq (m := 7 * toffLookupAddN wv b g p) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffLookupAddN wv b g p : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := cliffLookupAddN wv Wv b g p tOffv tT) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLookupAddN wv Wv) hmeas

/-- **The column, welded.** -/
theorem gLaRunwayAt_R_count_parsed_holds (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE obE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hw : wE.eval env [("T", tT), ("Tbar", tB)] = wv)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hto : toE.eval env [("T", tT), ("Tbar", tB)] = tOffv) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * wv + 20) env
        (Circ.call "gLaRunwayAt"
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, obE, ctE, toE, cbE] m))
      geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB) :=
  Meaning.SpecCost.intro
    (gLaRunwayAt_elab_cost env env off wE WE bE gE pE abE nbE plE phE rbE obE ctE toE cbE m hm
      tT rfl wv Wv b g p tOffv hw hW hb hg hp hto hw2)
    (gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg)

/-! ### §20e Concrete resource example

At w = 2, W = 3, bits = 4, gSep = pieceLen = 2, the resource proof prices a two-piece
lookup-add with runBase = 0, outBase = 4, addrBase = 10, ancBase = 12, PP bases 14 and 16,
ctrl = 18,
and cb = 0. This violates the source ctrl < cb requirement. The independent arbitrary
tables also do not establish the constructive phase-table contract. The theorem below is a nonzero
example of the resource column with more than one piece, not a witness of the full source
precondition. -/

theorem gLaRunwayAt_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 60 []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 4, .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 67, meas := 6 } := rfl

theorem gLaRunwayAt_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * 2 + 20) []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 4, .lit 18, .lit 0, .lit 0] MapExpr.idM))
      geLaRunwayReq geDefs 64
      (geCtxL 64 2 3 4 2 2 0 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gLaRunwayAt_R_count_parsed_holds 64 2 3 4 2 2 0
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 2) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 10) (.lit 12) (.lit 14) (.lit 16) (.lit 0)
    (.lit 4) (.lit 18) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl

/-! ### §20f The negative controls — one per table -/

theorem gLaRunwayAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 4, .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- **A `T`-blind `clifford` is refuted** — the `cliffQROM` half of the key. -/
theorem gLaRunwayAt_refutes_a_qrom_table_blind_cost (dim wv Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) (hnz : qromLeafSum Wv tOffv tT 0 wv ≠ 0) :
    ¬ specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
        { laRunwayCost wv Wv b g p tOffv tT with
          cliff := cliffLookupAddN wv Wv b g p tOffv tT - qromLeafSum Wv tOffv tT 0 wv } := by
  intro h
  have hgood := gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffLookupAdd"
        [.var "w", .var "W", .var "bits", .var "gSep", .var "pieceLen", .var "tOff"]))
        ∈ geLaRunwayReq.resource := by
    rw [gLaRunwayAt_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [laRunwayCost, cliffLookupAddN] at h2
  omega

/-! ### §21a Concrete loaded-cell resource example

The values wExp = wMul = 1, W = 3, bits = 4, gSep = pieceLen = 2, source/target
bases 0/10, output base 16, zone base 20, exponent base 28, ctrl = 29, and cb = 0 determine the
costs
below. They violate the source ctrl < cb requirement and are not a semantic precondition
witness. SpecCost asserts only the resource column; the general multi-piece cost example
remains valid when the supported semantic contract is specialized to a single piece. -/

theorem gLaRwAtLoaded_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 80 []
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 28, .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 71, meas := 6 } := rfl

theorem gLaRwAtLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 28, .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-! ## §22 The window loop of `gMultiplyAddRwLoaded` — a loop whose cell is a call with a moving
argument

The loop is `for 0 ≤ k < numWinMul: gLaRwAtLoaded(…, tOff := ((2·m + pass)·numWinMul + k)·tSize,
…)`. The gadget also folds the source's runways before the loop and unfolds them after it. This
section gives the loop body and `mulAddCliffN`, the loop's Clifford count when every window has
`wMul` bits. In the parsed line the last window is clipped (`min(wMul, …)`). The resource column of
the whole gadget is `gMultiplyAddRwLoaded_rw_R_count_parsed_holds` in
`Resource/Logical/Runway/MultiplyAddColumn.lean`. -/

/-- the per-trip record stride, spelled inline as a `.prog` body must (§9.3): it is
`measLookupAdd(wExp+wMul, W)` written out. -/
abbrev maStride (WE WM WW : GExpr) : GExpr :=
  .add (.add (.add (.sub (.pow (.lit 2) (.add WE WM)) (.lit 1)) WW)
             (.sub (.sub (.pow (.lit 2) (.div (.add WE WM) (.lit 2)))
                         (.div (.add WE WM) (.lit 2))) (.lit 1)))
       (.sub (.sub (.pow (.lit 2) (.sub (.add WE WM) (.div (.add WE WM) (.lit 2))))
                   (.sub (.add WE WM) (.div (.add WE WM) (.lit 2)))) (.lit 1))

abbrev maBody (WE WM WW BITS GS PL PB WB OB AZ EB EW M PASS NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) NWM
    (Circ.call "gLaRwAtLoaded"
      [WE, WM, WW, BITS, GS, PL,
       .add PB (.mul (.mod (.add M PASS) (.lit 2)) (.sub WB PB)),
       .add PB (.mul (.mod (.add (.add M PASS) (.lit 1)) (.lit 2)) (.sub WB PB)),
       OB, AZ, EB, EW, M, .var "k", CT,
       .mul (.add (.mul (.add (.mul (.lit 2) M) PASS) NWM) (.var "k")) TSZ,
       .add CB (.mul (.var "k") (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

def mulAddCliffN (weV wmV Wv b g p mv passv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT)

/-! ### §22a Concrete loaded-pass example

This example has four lookup windows, wExp = wMul = 1, W = 3, bits = 4,
gSep = pieceLen = 2, data bases 0/10, output base 16, zone base 20, exponent base 52, ctrl = 53,
and cb = 0. It violates ctrl < cb, so it is not a witness of the full source precondition. The
theorem below shows that the call has no price before elaboration. -/

theorem gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 52, .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = none := rfl

/-! ### §23a The two missing `.app` arities — seven and nine -/

/-- The unfold rule for a seven-parameter `define`. -/
theorem evalF_app7_unfold (nm p1 p2 p3 p4 p5 p6 p7 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6, p7], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G)
                            :: (p7, SExpr.evalF geDefs F c H) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- The unfold rule for a nine-parameter `define`. -/
theorem evalF_app9_unfold (nm p1 p2 p3 p4 p5 p6 p7 p8 p9 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5, p6, p7, p8, p9], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E, G, H, I, J])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E)
                            :: (p6, SExpr.evalF geDefs F c G)
                            :: (p7, SExpr.evalF geDefs F c H)
                            :: (p8, SExpr.evalF geDefs F c I)
                            :: (p9, SExpr.evalF geDefs F c J) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- The `Finset` form of `evalF_sum_nat`. -/
theorem geSumF (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat) (g : Nat → Nat)
    (hn : toN (SExpr.evalF geDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF geDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF geDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat geDefs f c v bd bo n g hn hpt, list_map_sum_range]

/-- A `Σ` binder does not disturb a name it does not shadow. The statement holds at an arbitrary
fuel, so it applies under nested binders. -/
theorem geUnder (c : Ctx) (v s : String) (w : ℂ) (x : Nat) (h : (v == s) = false)
    (hz : ∀ f, SExpr.evalF geDefs f c (.var s) = ((x : ℕ) : ℂ)) :
    ∀ f, SExpr.evalF geDefs f (c.withVar v w) (.var s) = ((x : ℕ) : ℂ) := by
  intro f
  rw [evalF_var_any]
  have hh : (c.withVar v w).lookupVar s = c.lookupVar s := by
    simp [Ctx.withVar, Ctx.lookupVar, h]
  rw [hh]
  have := hz f; rw [evalF_var_any] at this; exact this

theorem geSelfV (c : Ctx) (v : String) (x : Nat) :
    ∀ f, SExpr.evalF geDefs f (c.withVar v ((x : ℕ) : ℂ)) (.var v) = ((x : ℕ) : ℂ) := by
  intro f; rw [evalF_var_any]; simp [Ctx.withVar, Ctx.lookupVar]

/-- `withVar` touches `vars` only, so a table binding survives every `Σ` binder — `rfl`, and
    that is why the two tables are carried as one hypothesis on the outermost context. -/
theorem geArrUnder (c : Ctx) (v nm : String) (w : ℂ) (t : Nat → Nat)
    (h : ∀ j, c.lookupArr nm j = ((t j : ℕ) : ℂ)) :
    ∀ j, (c.withVar v w).lookupArr nm j = ((t j : ℕ) : ℂ) := h

/-! ### §23b The `*_defines` pins — `rfl` against `geGadgets`

The body of `gMultiplicationRwLoaded` needs its own theorem, because the body of
`gModExpIdealLoaded` contains only the call to it. -/

abbrev mrwBody (WE WM WW BITS GS PL PB WB OB AZ EB EW M NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, OB, AZ, EB, EW, M, .lit 0, NW, NWM, TSZ, CT, CB]
      (MapExpr.gen (.var "#i")))
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, OB, AZ, EB, EW, M, .lit 1, NW, NWM, TSZ, CT,
       .add CB (.mul NWM (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

theorem gMultiplicationRwLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gMultiplicationRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "outBase", "addrZone", "eBase", "eWin", "m", "numWin", "numWinMul", "tSize",
                    "ctrl", "cb"]
      ∧ d.body = mrwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "outBase")
                   (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "m") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- `m` is the loop binder here, not a parameter, so it survives `substE` as a `.var`.  It is
    passed twice — once as `eWin` and once as `m` — which is why the two `.var "m"`s below are not
    a transcription slip. -/
abbrev meBody (WE WM WW BITS GS PL PB WB OB AZ XW NM NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "m" (.lit 0) NM
    (Circ.call "gMultiplicationRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, OB, AZ, XW, .var "m", .var "m", NW, NWM, TSZ, CT,
       .add CB (.mul (.var "m") (.mul (.mul (.lit 2) NWM) (maStride WE WM WW)))]
      (MapExpr.gen (.var "#i")))

theorem gModExpIdealLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gModExpIdealLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "outBase", "addrZone", "expWire", "numMults", "numWin", "numWinMul",
                    "tSize", "ctrl", "cb", "nA"]
      ∧ d.body = meBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "outBase")
                   (.var "addrZone")
                   (.var "expWire") (.var "numMults") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §23c Closed forms without the fold pairs

`toffLaChain` and `cliffLaChain` also count the runway fold pairs, and `cliffLaChain` clips the last
window. The closed forms here leave out both, so they are not the values of the parsed `resource`
line. Those are in `Resource/Logical/Runway/ModExpColumn.lean`. -/

def toffLaChainN (weV wmV b g p nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (weV + wmV) b g p

/-- the three-level Clifford sum over multiplications, passes and windows, without fold pairs and
with full-width windows. -/
def modExpCliffN (weV wmV Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * m + pp) * nwm + k) * tsz) tT)

/-- the two passes of one multiplication — §22 at `pass = 0` and `pass = 1`. -/
def mulRwCliffN (weV wmV Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  mulAddCliffN weV wmV Wv b g p mv 0 nwm tsz tT
    + mulAddCliffN weV wmV Wv b g p mv 1 nwm tsz tT

def mulRwCost (weV wmV Wv b g p mv nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  { t := 2 * (nwm * (7 * toffLookupAddN (weV + wmV) b g p)),
    toff := 2 * (nwm * toffLookupAddN (weV + wmV) b g p),
    cliff := mulRwCliffN weV wmV Wv b g p mv nwm tsz tT,
    meas := 2 * (nwm * measLookupAddN (weV + wmV) Wv) }

def modExpCost (weV wmV Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) : Cost :=
  { t := 7 * toffLaChainN weV wmV b g p nm nwm,
    toff := toffLaChainN weV wmV b g p nm nwm,
    cliff := modExpCliffN weV wmV Wv b g p nm nwm tsz tT,
    meas := measLaChainN weV wmV Wv nm nwm }

/-- The sum over `p < 2` is the sum of the two passes. -/
theorem modExpCliffN_as_two_passes (weV wmV Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) :
    modExpCliffN weV wmV Wv b g p nm nwm tsz tT
      = ∑ m ∈ Finset.range nm, mulRwCliffN weV wmV Wv b g p m nwm tsz tT := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [mulRwCliffN, mulAddCliffN, Finset.sum_range_succ]

/-! ### §23e The spec half — three `define`s, and the three-level `Σ` -/

theorem measLaChain_lookup :
    geDefs.find? (fun q => q.1 == "measLaChain")
      = some ("measLaChain",
              { params := ["wExp", "wMul", "W", "numMults", "numWinMul"],
                body := SExpr.mul
                          (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
                          (.app "measLookupAdd"
                            [.add (.var "wExp") (.var "wMul"), .var "W"]) }) := rfl

theorem measLaChain_value (F : Nat) (c : Ctx) (A B C D E : SExpr) (weV wmV Wv nm nwm : Nat)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((Wv : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((nm : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((nwm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "measLaChain" [A, B, C, D, E])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) := by
  simp only [measLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app5_unfold "measLaChain" "wExp" "wMul" "W" "numMults" "numWinMul" _
        measLaChain_lookup (F + 4) c A B C D E,
      hA (F + 4), hB (F + 4), hC (F + 4), hD (F + 4), hE (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("W", ((Wv : ℕ) : ℂ)) :: ("numMults", ((nm : ℕ) : ℂ))
                      :: ("numWinMul", ((nwm : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lws : ∀ f, SExpr.evalF geDefs f c1 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c1 _ _ weV wmV (lwe f) (lwm f)
  exact evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm * nwm) (measLookupAddN (weV + wmV) Wv)
    (evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm) nwm
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 nm (evalF_lit_any geDefs (F + 4) c1 2) (lnm (F + 4)))
      (lnwm (F + 4)))
    (measLookupAdd_value F c1 _ _ (weV + wmV) Wv lws lW)

/-! ### §23f The context, the parse pin and the column -/

/-- Nine names and **two** tables.  `ctxOf` alone would read every table entry in `cliffLaChain` as
`0`. -/
noncomputable def geCtxME (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("numMults", nm), ("numWinMul", nwm),
                        ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxME_vars (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("numMults", ((nm : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ))] := rfl

theorem geCtxME_lookupT (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxME]

theorem geCtxME_lookupTbar (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxME]

theorem gModExpIdealLoaded_resource_is_the_parse :
    geModExpReq.resource =
      [ (ResKey.toffoli,
         .app "toffLaChain"
           [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
            .var "numMults", .var "numWinMul"])
      , (ResKey.t,
         .mul (.lit 7)
           (.app "toffLaChain"
             [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen",
              .var "numMults", .var "numWinMul"]))
      , (ResKey.clifford,
         .app "cliffLaChain"
           [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
            .var "numMults", .var "numWinMul", .var "tSize"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .app "measLaChain"
           [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"]) ] := rfl

/-! ### §23h The negative controls -/

theorem gModExpIdealLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 52, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = none := rfl

/-- The closed form `modExpCliffN` depends on the table: it is `568` with the example table and
`536` with the zero table. -/
theorem gModExpIdealLoaded_sees_the_table :
    modExpCliffN 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) = 568
      ∧ modExpCliffN 1 1 3 4 2 2 1 4 8 (fun _ => 0) = 536 := ⟨by decide, by decide⟩

end FormalRV.Audit.GidneyEkera2021.ResourceProof
