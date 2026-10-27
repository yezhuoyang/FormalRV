import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit

/-!
# GidneyEkera2021 resource proof: `mulInPlaceConst`, the spec half and the column

The spec half, nine `define`s and the `Σ` that reads a popcount (`popCount_value`, at this
artifact's argument order, `toffMulInPlace_value`, `cliffMulInPlace_value`); the parse pins and
the column welded (`mulInPlaceConst_R_count_parsed_holds`); anti-vacuity at a point both blocks'
`requires` admit and the negative controls; and the retraction of the first `cosetPrepFromZero`
column, whose subject circuit no longer exists, with its declarations commented out in place.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ### §14e THE SPEC HALF — nine `define`s, and the Σ that reads a POPCOUNT

`de := []` IS A TRUE CLAIM ABOUT `0`.  Every lookup below is `rfl` against `geDefs`, the real
`DefEnv` the parser produced, and a `.prog` edit breaks the `rfl` rather than silently rebinding.

THE FUEL BOOKKEEPING IS THE WHOLE DIFFICULTY.  `cliffCosetPrep` reaches `bit` through SIX
`.app` levels (`cliffCosetPrep → cliffMulInPlace → cliffMulAccConst → cliffCtrlAddConst →
popCount → bit`); a lemma stated one unit short bottoms out INSIDE the `Σ` and reads `0` at every
summand — a well-typed FALSE claim, silently.  Each lemma below therefore names its own `F + k`. -/

theorem popCount_lookup :
    geDefs.find? (fun p => p.1 == "popCount")
      = some ("popCount",
              { params := ["x", "n"],
                body := SExpr.sum "i" (.var "n") (.app "bit" [.var "x", .var "i"]) }) := rfl

theorem toffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "toffMulAccConst")
      = some ("toffMulAccConst",
              { params := ["bits"],
                body := SExpr.mul (.var "bits") (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem toffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "toffMulInPlace")
      = some ("toffMulInPlace",
              { params := ["bits"],
                body := SExpr.mul (.lit 2) (.app "toffMulAccConst" [.var "bits"]) }) := rfl

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "toffCosetPrep")
--       = some ("toffCosetPrep",
--               { params := ["bits"],
--                 body := SExpr.add (.app "toffMulInPlace" [.var "bits"])
--                                   (.app "toffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffCtrlAddConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffCtrlAddConst")
      = some ("cliffCtrlAddConst",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffAddConstInto_lookup :
    geDefs.find? (fun p => p.1 == "cliffAddConstInto")
      = some ("cliffAddConstInto",
              { params := ["bits", "cst"],
                body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                  (.app "cliffRelocAdder" [.var "bits"]) }) := rfl

theorem cliffMulAccConst_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulAccConst")
      = some ("cliffMulAccConst",
              { params := ["bits", "cst"],
                body := SExpr.sum "i" (.var "bits")
                          (.app "cliffCtrlAddConst"
                            [.var "bits",
                             .mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

theorem cliffMulInPlace_lookup :
    geDefs.find? (fun p => p.1 == "cliffMulInPlace")
      = some ("cliffMulInPlace",
              { params := ["bits", "cst", "cstInv"],
                body := SExpr.add
                          (.add (.app "cliffMulAccConst" [.var "bits", .var "cst"])
                                (.mul (.lit 3) (.var "bits")))
                          (.app "cliffMulAccConst"
                            [.var "bits",
                             .mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv"))
                                  (.pow (.lit 2) (.var "bits"))]) }) := rfl

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_lookup :
--     geDefs.find? (fun p => p.1 == "cliffCosetPrep")
--       = some ("cliffCosetPrep",
--               { params := ["bits", "cm", "N", "Ninv", "k"],
--                 body := SExpr.add
--                           (.add (.var "cm")
--                                 (.app "cliffMulInPlace" [.var "bits", .var "N", .var "Ninv"]))
--                           (.app "cliffAddConstInto" [.var "bits", .var "k"]) }) := rfl

/-- The `.app` arm at a FIVE-parameter `define` — `cliffCosetPrep` is the only one in this file. -/
theorem evalF_app5_unfold (nm p1 p2 p3 p4 p5 : String) (bd : SExpr)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := [p1, p2, p3, p4, p5], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E : SExpr) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A, B, C, D, E])
      = SExpr.evalF geDefs F
          { c with vars := (p1, SExpr.evalF geDefs F c A)
                            :: (p2, SExpr.evalF geDefs F c B)
                            :: (p3, SExpr.evalF geDefs F c C)
                            :: (p4, SExpr.evalF geDefs F c D)
                            :: (p5, SExpr.evalF geDefs F c E) :: c.vars } bd := by
  conv_lhs => rw [SExpr.evalF]
  rw [hlk]; rfl

/-- **`popCount(X, N)` READS AS `popcN`.**

THE ARGUMENT ORDER IS THE OPPOSITE OF THE CUCCARO LANE'S `popc(n, x)`, which is exactly why
`CorpusArithResourceCuccaro.popc_value_gen` cannot be reused: its `hlk` hypothesis pins
`params := ["n","x"]` and this artifact says `["x","n"]`.  The recipe is the same; the lemma is
not.  THE FUEL IS `F+2`: one unit enters `popCount`, a second enters `bit`. -/
theorem popCount_value (F : Nat) (c : Ctx) (X N : SExpr) (xv nv : Nat)
    (hX : ∀ f, SExpr.evalF geDefs f c X = ((xv : ℕ) : ℂ))
    (hN : ∀ f, SExpr.evalF geDefs f c N = ((nv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [X, N])
      = ((FormalRV.QParamSpec.BasisCostAlgebra.popcN xv nv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "popCount" "x" "n" _ popCount_lookup (F + 1) c X N,
      hX (F + 1), hN (F + 1)]
  set c1 : Ctx :=
    { c with vars := ("x", ((xv : ℕ) : ℂ)) :: ("n", ((nv : ℕ) : ℂ)) :: c.vars } with hc1
  have l2 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 1) c1 "i" (.var "n") _ nv
      (fun j => if xv.testBit j then 1 else 0) ?_ ?_).trans ?_
  · rw [evalF_var_any, l2]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have m1 : c2.lookupVar "x" = ((xv : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have m2 : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    exact evalF_bit_call F c2 _ _ xv j
      (by rw [evalF_var_any]; exact m1) (by rw [evalF_var_any]; exact m2)
  · rw [list_map_sum_range]; rfl

/-- ANTI-VACUITY — the chain COMPUTES, and it computes the right thing: `popCount(5, 3) = 2`,
    not `3` and not `0`.  A value lemma no instance can meet proves nothing. -/
theorem popCount_value_is_satisfiable (F : Nat) (c : Ctx) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "popCount" [.lit 5, .lit 3]) = ((2 : Nat) : ℂ) := by
  rw [popCount_value F c (.lit 5) (.lit 3) 5 3
        (fun _ => evalF_lit_any _ _ _ 5) (fun _ => evalF_lit_any _ _ _ 3),
      show FormalRV.QParamSpec.BasisCostAlgebra.popcN 5 3 = 2 from by decide]

/-- `2·n` and `4·n` — the two one-parameter adder `define`s, parametric in the coefficient. -/
theorem relocAdder_coef_value (F : Nat) (c : Ctx) (nm : String) (coef : Nat) (A : SExpr) (av : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((av : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app nm [A]) = ((coef * av : ℕ) : ℂ) := by
  rw [evalF_app1_unfold nm "n" _ hlk F c A, hA F]
  set c1 : Ctx := { c with vars := ("n", ((av : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "n" = ((av : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs F c1 _ _ coef av (evalF_lit_any geDefs F c1 coef)
    (by rw [evalF_var_any]; exact l1)

theorem toffMulAccConst_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "toffMulAccConst" [B])
      = ((bits * (2 * bits) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulAccConst" "bits" _ toffMulAccConst_lookup (F + 1) c B, hB (F + 1)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ bits (2 * bits) (l1 (F + 1))
    (relocAdder_coef_value F c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

theorem toffMulInPlace_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffMulInPlace" [B])
      = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffMulInPlace" "bits" _ toffMulInPlace_lookup (F + 2) c B, hB (F + 2)]
  set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (bits * (2 * bits))
    (evalF_lit_any geDefs (F + 2) c1 2) (toffMulAccConst_value F c1 _ bits l1)

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem toffCosetPrep_value (F : Nat) (c : Ctx) (B : SExpr) (bits : Nat)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 4) c (SExpr.app "toffCosetPrep" [B])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) := by
--   rw [evalF_app1_unfold "toffCosetPrep" "bits" _ toffCosetPrep_lookup (F + 3) c B, hB (F + 3)]
--   set c1 : Ctx := { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: c.vars } with hc1
--   have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   exact evalF_add_nat geDefs (F + 3) c1 _ _ (2 * (bits * (2 * bits))) (2 * bits)
--     (toffMulInPlace_value F c1 _ bits l1)
--     (relocAdder_coef_value (F + 2) c1 "toffRelocAdder" 2 _ bits toffRelocAdder_lookup l1)

/-- `cliffCtrlAddConst` and `cliffAddConstInto` have IDENTICAL bodies, so one lemma serves both —
    and saying so is a finding about the artifact, not a shortcut. -/
theorem cliffCtrlAdd_shape_value (F : Nat) (c : Ctx) (nm : String) (B Cst : SExpr)
    (bits cst : Nat)
    (hlk : geDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["bits", "cst"],
                    body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "bits"]))
                                      (.app "cliffRelocAdder" [.var "bits"]) }))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app nm [B, Cst])
      = ((2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits + 4 * bits : ℕ) : ℂ) := by
  rw [evalF_app2_unfold nm "bits" "cst" _ hlk (F + 2) c B Cst, hB (F + 2), hC (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have l2 : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _
    (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits) (4 * bits)
    (evalF_mul_nat geDefs (F + 2) c1 _ _ 2 (FormalRV.QParamSpec.BasisCostAlgebra.popcN cst bits)
      (evalF_lit_any geDefs (F + 2) c1 2)
      (popCount_value F c1 _ _ cst bits l2 l1))
    (relocAdder_coef_value (F + 1) c1 "cliffRelocAdder" 4 _ bits cliffRelocAdder_lookup l1)

/-- **THE Σ OVER A MOVING CONSTANT.**  This is the spec-side twin of
`mulAccConst_elab_cost`: the summand's SECOND argument depends on the binder, so the two sides meet
only because both are a `Finset.range` sum of the same ℕ-valued function. -/
theorem cliffMulAccConst_value (F : Nat) (c : Ctx) (B Cst : SExpr) (bits cst : Nat)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "cliffMulAccConst" [B, Cst])
      = ((mulAccCliffN bits cst : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "cliffMulAccConst" "bits" "cst" _ cliffMulAccConst_lookup (F + 3) c B Cst,
      hB (F + 3), hC (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "bits") _ bits
      (fun j => 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ j) % 2 ^ bits) bits + 4 * bits)
      ?_ ?_).trans ?_
  · rw [evalF_var_any, lb]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "i" ((j : ℕ) : ℂ) with hc2
    have mb : ∀ f, SExpr.evalF geDefs f c2 (.var "bits") = ((bits : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mbv : c2.lookupVar "bits" = ((bits : ℕ) : ℂ) := by
      rw [hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mc : ∀ f, SExpr.evalF geDefs f c2 (.var "cst") = ((cst : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2, hc1]; simp [Ctx.withVar, Ctx.lookupVar]
    have mi : c2.lookupVar "i" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have harg : ∀ f, SExpr.evalF geDefs f c2
        (.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i"))) (.pow (.lit 2) (.var "bits")))
        = (((cst * 2 ^ j) % 2 ^ bits : ℕ) : ℂ) := by
      intro f
      exact evalF_mod_nat geDefs f c2 _ _ (cst * 2 ^ j) (2 ^ bits) (by positivity)
        (evalF_mul_nat geDefs f c2 _ _ cst (2 ^ j) (mc f)
          (evalF_pow_two_var geDefs f c2 "i" j mi))
        (evalF_pow_two_var geDefs f c2 "bits" bits mbv)
    exact cliffCtrlAdd_shape_value F c2 "cliffCtrlAddConst" _ _ bits ((cst * 2 ^ j) % 2 ^ bits)
      cliffCtrlAddConst_lookup mb harg
  · rw [list_map_sum_range]; rfl

/-- `hle : cstInv ≤ 2^bits` IS LOAD-BEARING AND IT IS THE BLOCK'S OWN `requires`.
`SExpr.evalF` subtracts in ℂ and ℕ truncates at zero, so without it the two disagree on exactly
the inputs `mulInPlaceConst`'s `requires cstInv < 2^bits` is there to exclude.  Stated, not
hypothesised away. -/
theorem cliffMulInPlace_value (F : Nat) (c : Ctx) (B Cst CstInv : SExpr)
    (bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits)
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c Cst = ((cst : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c CstInv = ((cstInv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffMulInPlace" [B, Cst, CstInv])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffMulInPlace" "bits" "cst" "cstInv" _ cliffMulInPlace_lookup (F + 4)
        c B Cst CstInv, hB (F + 4), hC (F + 4), hI (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cst", ((cst : ℕ) : ℂ))
                      :: ("cstInv", ((cstInv : ℕ) : ℂ)) :: c.vars } with hc1
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lbv : c1.lookupVar "bits" = ((bits : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lc : ∀ f, SExpr.evalF geDefs f c1 (.var "cst") = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have li : ∀ f, SExpr.evalF geDefs f c1 (.var "cstInv") = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have harg : ∀ f, SExpr.evalF geDefs f c1
      (.mod (.sub (.pow (.lit 2) (.var "bits")) (.var "cstInv")) (.pow (.lit 2) (.var "bits")))
      = (((2 ^ bits - cstInv) % 2 ^ bits : ℕ) : ℂ) := by
    intro f
    exact evalF_mod_nat geDefs f c1 _ _ (2 ^ bits - cstInv) (2 ^ bits) (by positivity)
      (evalF_sub_nat geDefs f c1 _ _ (2 ^ bits) cstInv hle
        (evalF_pow_two_var geDefs f c1 "bits" bits lbv) (li f))
      (evalF_pow_two_var geDefs f c1 "bits" bits lbv)
  show SExpr.evalF geDefs (F + 4) c1 _ = _
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (mulAccCliffN bits cst + 3 * bits) (mulAccCliffN bits ((2 ^ bits - cstInv) % 2 ^ bits))
    (evalF_add_nat geDefs (F + 4) c1 _ _ (mulAccCliffN bits cst) (3 * bits)
      (cliffMulAccConst_value F c1 _ _ bits cst lb lc)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 3 bits (evalF_lit_any geDefs (F + 4) c1 3)
        (lb (F + 4))))
    (cliffMulAccConst_value F c1 _ _ bits ((2 ^ bits - cstInv) % 2 ^ bits) lb harg)

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cliffCosetPrep_value (F : Nat) (c : Ctx) (B Cm Nn Ninv K : SExpr)
--     (bits cm nn ninv kv : Nat) (hle : ninv ≤ 2 ^ bits)
--     (hB : ∀ f, SExpr.evalF geDefs f c B = ((bits : ℕ) : ℂ))
--     (hcm : ∀ f, SExpr.evalF geDefs f c Cm = ((cm : ℕ) : ℂ))
--     (hn : ∀ f, SExpr.evalF geDefs f c Nn = ((nn : ℕ) : ℂ))
--     (hi : ∀ f, SExpr.evalF geDefs f c Ninv = ((ninv : ℕ) : ℂ))
--     (hk : ∀ f, SExpr.evalF geDefs f c K = ((kv : ℕ) : ℂ)) :
--     SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffCosetPrep" [B, Cm, Nn, Ninv, K])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) := by
--   rw [evalF_app5_unfold "cliffCosetPrep" "bits" "cm" "N" "Ninv" "k" _ cliffCosetPrep_lookup (F + 5)
--         c B Cm Nn Ninv K, hB (F + 5), hcm (F + 5), hn (F + 5), hi (F + 5), hk (F + 5)]
--   set c1 : Ctx :=
--     { c with vars := ("bits", ((bits : ℕ) : ℂ)) :: ("cm", ((cm : ℕ) : ℂ))
--                       :: ("N", ((nn : ℕ) : ℂ)) :: ("Ninv", ((ninv : ℕ) : ℂ))
--                       :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
--   have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lcm : ∀ f, SExpr.evalF geDefs f c1 (.var "cm") = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have ln : ∀ f, SExpr.evalF geDefs f c1 (.var "N") = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have li : ∀ f, SExpr.evalF geDefs f c1 (.var "Ninv") = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   have lk : ∀ f, SExpr.evalF geDefs f c1 (.var "k") = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
--   show SExpr.evalF geDefs (F + 5) c1 _ = _
--   refine evalF_add_nat geDefs (F + 5) c1 _ _
--     (cm + mulInPlaceCliffN bits nn ninv)
--     (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)
--     (evalF_add_nat geDefs (F + 5) c1 _ _ cm (mulInPlaceCliffN bits nn ninv)
--       (lcm (F + 5))
--       (cliffMulInPlace_value F c1 _ _ _ bits nn ninv hle lb ln li))
--     (cliffCtrlAdd_shape_value (F + 2) c1 "cliffAddConstInto" _ _ bits kv
--       cliffAddConstInto_lookup lb lk)

/-! ### §14f THE PARSE PINS AND THE COLUMNS

SIX entries each — neither block declares `depth`, `width` or `ops`, and both DO declare
`qubits`, which `specCostOK` reads as `True`.  The `rcases` chains are six long accordingly. -/

theorem mulInPlaceConst_resource_is_the_parse :
    geMulReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_resource_is_the_parse :
--     geCosetReq.resource =
--       [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits"])
--       , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits"]))
--       , (ResKey.clifford,
--          .app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
--       , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

theorem mulInPlaceConst_R_count_parsed (dim bits cst cstInv : Nat) (hle : cstInv ≤ 2 ^ bits) :
    specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv)
      (mulInPlaceCost bits cst cstInv) := by
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have htoff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "toffMulInPlace" [.var "bits"]) = ((2 * (bits * (2 * bits)) : ℕ) : ℂ) :=
    toffMulInPlace_value 61 _ _ bits lb
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  intro key val hmem
  rw [mulInPlaceConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits))) htoff
  · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)))) ?_
    rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
  · exact toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial   -- `qubits` is NOT a `specCostOK` key

/-- THE CONTEXT IS `geCtxMul`, NOT `geCtxCoset`: `cosetPrepFromZero`'s own names are
`bits, cm, N, Ninv, k`, so it gets its OWN five-name context.  A shared one would read `N` as `0`
and prove a column about `popcN 0 bits = 0`. -/
noncomputable def geCtxCoset (dim bits cm nn ninv kv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("k", kv)]

theorem geCtxCoset_vars (dim bits cm nn ninv kv : Nat) :
    (geCtxCoset dim bits cm nn ninv kv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("k", ((kv : ℕ) : ℂ))] := rfl

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) :
--     specCostOK geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (cosetPrepCost bits cm nn ninv kv) := by
--   have lb : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "bits")
--       = ((bits : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lcm : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "cm")
--       = ((cm : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have ln : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "N")
--       = ((nn : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have li : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "Ninv")
--       = ((ninv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have lk : ∀ f, SExpr.evalF geDefs f (geCtxCoset dim bits cm nn ninv kv) (.var "k")
--       = ((kv : ℕ) : ℂ) := by
--     intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxCoset_vars]
--   have htoff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "toffCosetPrep" [.var "bits"])
--       = ((2 * (bits * (2 * bits)) + 2 * bits : ℕ) : ℂ) :=
--     toffCosetPrep_value 60 _ _ bits lb
--   have hcliff : SExpr.evalF geDefs 64 (geCtxCoset dim bits cm nn ninv kv)
--       (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "k"])
--       = ((cm + mulInPlaceCliffN bits nn ninv
--           + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits) : ℕ) : ℂ) :=
--     cliffCosetPrep_value 58 _ _ _ _ _ _ bits cm nn ninv kv hle lb lcm ln li lk
--   intro key val hmem
--   rw [cosetPrepFromZero_resource_is_the_parse] at hmem
--   simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
--   rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
--   · exact toI_of_natCast_eq (m := 2 * (bits * (2 * bits)) + 2 * bits) htoff
--   · refine toI_of_natCast_eq (m := 7 * (2 * (bits * (2 * bits)) + 2 * bits)) ?_
--     rw [evalF_mul', evalF_lit', htoff]; push_cast; ring
--   · exact toI_of_natCast_eq
--       (m := cm + mulInPlaceCliffN bits nn ninv
--             + (2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN kv bits + 4 * bits)) hcliff
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
--   · trivial   -- `qubits` is NOT a `specCostOK` key

/-! ### §14g THE COLUMNS, WELDED

The `∃` inside `SpecCost` is what makes these say something: `Circ.cost?` is `none` on any
surviving `.call`, so `some` here says NO `.call` survived the elaboration. -/

theorem mulInPlaceConst_R_count_parsed_holds (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
    (bitsE cstE cstInvE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbits : bitsE.eval env [] = bits) (hcst : cstE.eval env [] = cst)
    (hcstInv : cstInvE.eval env [] = cstInv) :
    SpecCost env []
      (elabAt geGadgets [] (off + 17) env
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regBaseE, accBaseE, addBaseE] m))
      geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) :=
  Meaning.SpecCost.intro
    (mulInPlaceConst_elab_cost env env off bitsE cstE cstInvE regBaseE accBaseE addBaseE m hm
      bits cst cstInv hbits hcst hcstInv)
    (mulInPlaceConst_R_count_parsed dim bits cst cstInv hle)

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_R_count_parsed_holds (dim bits cm nn ninv kv : Nat)
--     (hle : ninv ≤ 2 ^ bits) (env : VarEnv) (off : Nat)
--     (bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE : GExpr) (m : MapExpr) (hm : m.isId = true)
--     (hbits : bitsE.eval env [] = bits) (hcm : cmE.eval env [] = cm)
--     (hnn : nnE.eval env [] = nn) (hni : ninvE.eval env [] = ninv) (hk : kE.eval env [] = kv) :
--     SpecCost env []
--       (elabAt geGadgets [] (off + 20) env
--         (Circ.call "cosetPrepFromZero"
--           [bitsE, cmE, nnE, ninvE, kE, regBaseE, accBaseE, addBaseE] m))
--       geCosetReq geDefs 64 (geCtxCoset dim bits cm nn ninv kv) :=
--   Meaning.SpecCost.intro
--     (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regBaseE accBaseE addBaseE m hm
--       bits cm nn ninv kv hbits hcm hnn hni hk)
--     (cosetPrepFromZero_R_count_parsed dim bits cm nn ninv kv hle)

/-! ### §14h ANTI-VACUITY — AT A POINT BOTH BLOCKS' OWN `requires` ADMIT

AN UNSATISFIABLE `requires` PASSES EVERY GATE.  The witnesses below are checked conjunct by
conjunct, NUMERICALLY, with non-overlapping registers:

`mulInPlaceConst` at `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 3, addBase = 6`:
`0 < 3` ✓; `3·3 % 8 = 1` ✓ (a GENUINE inverse pair, not `1·1`); `3 < 8` ✓; `3 < 8` ✓;
`0 + 3 ≤ 3` ✓; `3 + 3 ≤ 6` ✓; `6 + 3 + 1 = 10 ≤ dim = 64` ✓.

`cosetPrepFromZero` at `bits = 3, cm = 2, N = 5, Ninv = 5, k = 1`:
`0 < 2` ✓; `2 ≤ 3` ✓; `1 < 5` ✓; `5 % 2 = 1` ✓; `5·5 % 8 = 25 % 8 = 1` ✓; `5 < 8` ✓; `5 < 8` ✓;
and the same three register separations. -/

theorem mulInPlaceConst_column_is_satisfiable :
    SpecCost [] []
      (elabAt geGadgets [] (0 + 17) []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      geMulReq geDefs 64 (geCtxMul 64 3 3 3) :=
  mulInPlaceConst_R_count_parsed_holds 64 3 3 3 (by norm_num) [] 0
    (.lit 3) (.lit 3) (.lit 3) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl rfl rfl rfl

-- RETRACTED 2026-08-25 — see §14j.  `GE2021.prog` moved under this column at commit
-- 50b5e466 and every line below is FALSE against the artifact as it now parses.
-- theorem cosetPrepFromZero_column_is_satisfiable :
--     SpecCost [] []
--       (elabAt geGadgets [] (0 + 20) []
--         (Circ.call "cosetPrepFromZero"
--           [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
--       geCosetReq geDefs 64 (geCtxCoset 64 3 2 5 5 1) :=
--   cosetPrepFromZero_R_count_parsed_holds 64 3 2 5 5 1 (by norm_num) [] 0
--     (.lit 3) (.lit 2) (.lit 5) (.lit 5) (.lit 1) (.lit 0) (.lit 3) (.lit 6) MapExpr.idM rfl
--     rfl rfl rfl rfl rfl

/-- AND THE NUMBER IS NOT `0`.  `36` Toffoli, `252` T and `99` Clifford at `bits = 3` — the
    three numbers §14's preamble quotes, computed by the elaborator off the artifact. -/
theorem mulInPlaceConst_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- **RE-MEASURED 2026-08-25 AND THE NUMBER MOVED.**  This line used to read
`{ t := 294, toff := 42, cliff := 115 }` and was named `…_fortytwo_toffoli`.  Commit `50b5e466`
replaced `mulInPlaceConst` by `mulFromLowConst` inside `cosetPrepFromZero`, so the circuit is a
different circuit and it costs `36` Toffolis, not `42`.  The `rfl` is the only reason this was
caught: a `Circ.cost?` pin against the ARTIFACT moves when the artifact does — which is exactly what
`cosetPrepFromZero`'s `resource` column (now retracted, §14j) failed to do, because its olean was
never invalidated. -/
theorem cosetPrepFromZero_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-! ### §14i THE NEGATIVE CONTROLS -/

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulInPlaceConst"
        [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "cosetPrepFromZero"
        [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM)
      = none := rfl

/-- **THE COLUMN CAN REFUSE, AND THE POPCOUNT IS WHAT IT REFUSES ON.**  Stated at an ARBITRARY
`Cost`, so it is about the COLUMN and not about one unlucky number.  This is what separates a
column that reads the constant `cst` from one blind to it: `cliffMulInPlace` genuinely depends on
the multiplier's Hamming-weight profile, and a cost that gets it wrong is rejected. -/
theorem mulInPlaceConst_refutes_a_wrong_clifford (dim bits cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ bits) (kc : Cost) (hk : kc.cliff ≠ mulInPlaceCliffN bits cst cstInv) :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul dim bits cst cstInv) kc := by
  intro h
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "bits")
      = ((bits : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mbits dim bits cst cstInv
  have lc : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cst")
      = ((cst : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcst dim bits cst cstInv
  have li : ∀ f, SExpr.evalF geDefs f (geCtxMul dim bits cst cstInv) (.var "cstInv")
      = ((cstInv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact look_mcstInv dim bits cst cstInv
  have hcliff : SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      = ((mulInPlaceCliffN bits cst cstInv : ℕ) : ℂ) :=
    cliffMulInPlace_value 59 _ _ _ _ bits cst cstInv hle lb lc li
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])
      ∈ geMulReq.resource := by
    rw [mulInPlaceConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF geDefs 64 (geCtxMul dim bits cst cstInv)
      (SExpr.app "cliffMulInPlace" [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := mulInPlaceCliffN bits cst cstInv) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- AND THE CONTROL IS INHABITED — at `bits = 3, cst = 3, cstInv = 3` the true value is `99`,
    so a `Cost` claiming `98` is REJECTED.  Without this the refutation above could be vacuous. -/
theorem mulInPlaceConst_refutes_ninetyeight :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul 64 3 3 3) { cliff := 98 } :=
  mulInPlaceConst_refutes_a_wrong_clifford 64 3 3 3 (by norm_num) { cliff := 98 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])



/-! ### §14j **THE `cosetPrepFromZero` COLUMN IS RETRACTED — 2026-08-25**

**IT WAS NOT DISPROVED.  ITS SUBJECT CIRCUIT CEASED TO EXIST.**  Commit `50b5e466` rewrote
`cosetPrepFromZero` to call `mulFromLowConst` (a new gadget that runs `mulAccConstLow` over the low
`cm` wires, then `accYSwapG`, then the full-width `mulAccConst`) instead of `mulInPlaceConst`, and
took `GE2021.prog` from 33 gadgets to 35.  The ten declarations below are commented out, verbatim
and in place, because deleting them would erase the evidence of what was claimed.

## HOW IT WENT UNDETECTED, WHICH IS THE PART WORTH KEEPING

`lake` does not track `.prog` files, so the commit that moved the artifact did not invalidate this
module's olean.  The file kept reporting `Build completed successfully` against a CACHED parse.  The
next edit to THIS file — §15's, about the QROM and touching nothing in §14 — forced the re-parse,
and FIVE `rfl` pins failed at once:

  `geGadgets_count` (33 -> 35) · `cosetPrepFromZero_defines` · `toffCosetPrep_lookup` ·
  `cliffCosetPrep_lookup` · `cosetPrepFromZero_resource_is_the_parse`

**THE PINS ARE WHAT SAID IT.**  A column whose obligation is `rfl` AGAINST THE PARSE cannot stay
true about a stale circuit once anything forces a rebuild — which is exactly the property the
`*_defines` / `*_lookup` / `*_is_the_parse` discipline is for.  It is also the argument for this
file's REBUILD MARKER, which `50b5e466` did not bump.

## WHAT WOULD RE-CLOSE IT, MEASURED

The `resource` line moved too: `toffCosetPrep` now takes `(bits, cm)`, and the descent gains a
level.  What is missing is `mulAccConstLow_elab_cost` (the `mulAccConst` proof at a `low`-bounded
loop), `mulFromLowConst_elab_cost`, and the four `define` values `toffMulAccConstLow`,
`cliffMulAccConstLow`, `toffMulFromLow`, `cliffMulFromLow`.  NO NEW RULE — §14's own
`mulAccConst_elab_cost`, `accYSwapG_elab_cost` and `popCount_value` are the shapes needed.  The
concrete circuit now costs `{ t := 252, toff := 36, cliff := 101 }` at
`(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`, which
`cosetPrepFromZero_circuit_costs_thirtysix_toffoli` pins live. -/

-- §14 — the popcount-Σ and the six-level descent (2026-08-25)
#print axioms cPrepMasked_defines
#print axioms cPrepConst_defines
#print axioms cxCascade_defines
#print axioms accYSwapG_defines
#print axioms ctrlAddConst_defines
#print axioms addConstInto_defines
#print axioms mulAccConst_defines
#print axioms mulInPlaceConst_defines
#print axioms cPrepMasked_elab_cost
#print axioms cxCascade_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms ctrlAddConst_elab_cost
#print axioms addConstInto_elab_cost
#print axioms mulAccConst_elab_cost
#print axioms mulInPlaceConst_elab_cost
#print axioms popCount_value
#print axioms popCount_value_is_satisfiable
#print axioms cliffMulAccConst_value
#print axioms cliffMulInPlace_value
#print axioms mulInPlaceConst_R_count_parsed
#print axioms mulInPlaceConst_R_count_parsed_holds
#print axioms mulInPlaceConst_column_is_satisfiable
#print axioms mulInPlaceConst_circuit_costs_thirtysix_toffoli
#print axioms cosetPrepFromZero_circuit_costs_thirtysix_toffoli
#print axioms mulInPlaceConst_refutes_a_wrong_clifford
#print axioms mulInPlaceConst_refutes_ninetyeight

end FormalRV.Audit.GidneyEkera2021.ResourceProof
