import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops.MulInPlaceCircuit

/-!
# GidneyEkera2021 resource proof: `mulInPlaceConst`, the spec half and the column

The spec half, nine `define`s and the `Σ` that reads a popcount (`popCount_value`, at this
artifact's argument order, `toffMulInPlace_value`, `cliffMulInPlace_value`); the parse pins and
the column welded (`mulInPlaceConst_R_count_parsed_holds`); anti-vacuity at a point both blocks'
`requires` admit and the negative controls; and the cost of the `cosetPrepFromZero` circuit at
one point (its column is `MulFromLow` §17).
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

/-! ### §14e The spec half — nine `define`s, and the Σ that reads a popcount

`de := []` is a true claim about `0`.  Every lookup below is `rfl` against `geDefs`, the real
`DefEnv` the parser produced, and a `.prog` edit breaks the `rfl` rather than silently rebinding.

The fuel bookkeeping is the whole difficulty.  `cliffCosetPrep` reaches `bit` through six
`.app` levels (`cliffCosetPrep → cliffMulInPlace → cliffMulAccConst → cliffCtrlAddConst →
popCount → bit`); a lemma stated one unit short bottoms out INSIDE the `Σ` and reads `0` at every
summand — a well-typed false claim, silently.  Each lemma below therefore names its own `F + k`. -/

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

/-- The `.app` arm at a five-parameter `define` — `cliffCosetPrep` is the only one in this file. -/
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

/-- **`popCount(X, N)` reads as `popcN`.**

The argument order is the opposite of the Cuccaro lane's `popc(n, x)`, which is exactly why
`CorpusArithResourceCuccaro.popc_value_gen` cannot be reused: its `hlk` hypothesis pins
`params := ["n","x"]` and this artifact says `["x","n"]`.  The recipe is the same; the lemma is
not.  The fuel is `F+2`: one unit enters `popCount`, a second enters `bit`. -/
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

/-- Anti-vacuity — the chain computes, and it computes the right thing: `popCount(5, 3) = 2`,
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

/-- `cliffCtrlAddConst` and `cliffAddConstInto` have identical bodies, so one lemma serves both —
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

/-- **The Σ over a moving constant.**  This is the spec-side twin of
`mulAccConst_elab_cost`: the summand's second argument depends on the binder, so the two sides meet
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
      (fun j => 2 * FormalRV.QParamSpec.BasisCostAlgebra.popcN ((cst * 2 ^ j) % 2 ^ bits) bits +
      4 * bits) ?_ ?_).trans ?_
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

/-- `hle : cstInv ≤ 2^bits` is load-bearing and it is the block's own `requires`.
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

/-! ### §14f The parse pins and the columns

Six entries each — neither block declares `depth`, `width` or `ops`, and both do declare
`qubits`, which `specCostOK` reads as `True`.  The `rcases` chains are six long accordingly. -/

theorem mulInPlaceConst_resource_is_the_parse :
    geMulReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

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
  · trivial   -- `qubits` is not a `specCostOK` key

/-- The context is `geCtxMul`, not `geCtxCoset`: `cosetPrepFromZero`'s own names are
`bits, cm, N, Ninv, k`, so it gets its own five-name context.  A shared one would read `N` as `0`
and prove a column about `popcN 0 bits = 0`. -/
noncomputable def geCtxCoset (dim bits cm nn ninv kv : Nat) : Ctx :=
  ctxOf geTopReq dim [("bits", bits), ("cm", cm), ("N", nn), ("Ninv", ninv), ("k", kv)]

theorem geCtxCoset_vars (dim bits cm nn ninv kv : Nat) :
    (geCtxCoset dim bits cm nn ninv kv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("bits", ((bits : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ)),
       ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("k", ((kv : ℕ) : ℂ))] := rfl

/-! ### §14g The columns, welded

The `∃` inside `SpecCost` is what makes these say something: `Circ.cost?` is `none` on any
surviving `.call`, so `some` here says no `.call` survived the elaboration. -/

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

/-! ### §14h Anti-vacuity — at a point both blocks' own `requires` admit

An unsatisfiable `requires` passes every gate.  The witnesses below are checked conjunct by
conjunct, numerically, with non-overlapping registers:

`mulInPlaceConst` at `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 3, addBase = 6`:
`0 < 3` ✓; `3·3 % 8 = 1` ✓ (a genuine inverse pair, not `1·1`); `3 < 8` ✓; `3 < 8` ✓;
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

/-- And the number is not `0`.  `36` Toffoli, `252` T and `99` Clifford at `bits = 3` — the
    three numbers §14's preamble quotes, computed by the elaborator off the artifact. -/
theorem mulInPlaceConst_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- `cosetPrepFromZero` calls `mulFromLowConst`, and at this point it costs `36` Toffolis.  A
`Circ.cost?` pin against the artifact fails when the artifact's circuit changes. -/
theorem cosetPrepFromZero_circuit_costs_thirtysix_toffoli :
    Circ.cost? [] []
      (elabAt geGadgets [] 30 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-! ### §14i The negative controls -/

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "mulInPlaceConst"
        [.lit 3, .lit 3, .lit 3, .lit 0, .lit 3, .lit 6] MapExpr.idM) = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (Circ.call "cosetPrepFromZero"
        [.lit 3, .lit 2, .lit 5, .lit 5, .lit 1, .lit 0, .lit 3, .lit 6] MapExpr.idM)
      = none := rfl

/-- **The column can refuse, and the popcount is what it refuses on.**  Stated at an arbitrary
`Cost`, so it is about the column and not about one unlucky number.  This is what separates a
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

/-- And the control is inhabited — at `bits = 3, cst = 3, cstInv = 3` the true value is `99`,
    so a `Cost` claiming `98` is rejected.  Without this the refutation above could be vacuous. -/
theorem mulInPlaceConst_refutes_ninetyeight :
    ¬ specCostOK geMulReq geDefs 64 (geCtxMul 64 3 3 3) { cliff := 98 } :=
  mulInPlaceConst_refutes_a_wrong_clifford 64 3 3 3 (by norm_num) { cliff := 98 }
    (by
      first
        | decide
        | norm_num [mulInPlaceCliffN, mulAccCliffN,
            FormalRV.QParamSpec.BasisCostAlgebra.popcN, Finset.sum_range_succ])



/-! ### §14j `cosetPrepFromZero` is not priced through `mulInPlaceConst`

`cosetPrepFromZero` calls `mulFromLowConst` (which runs `mulAccConstLow` over the low `cm` wires,
then `accYSwapG`, then the full-width `mulAccConst`), not `mulInPlaceConst`, so a column priced
through `mulInPlaceConst` does not hold for the artifact; its column is `MulFromLow` §17.  The
circuit costs
`{ t := 252, toff := 36, cliff := 101 }` at `(bits, cm, N, Ninv, k) = (3, 2, 5, 5, 1)`
(`cosetPrepFromZero_circuit_costs_thirtysix_toffoli`).

`lake` does not track `.prog` files, so an edit to the artifact does not invalidate this module's
olean; the `rfl` pins against the parse (`*_defines`, `*_lookup`, `*_is_the_parse`) fail as soon
as a re-parse is forced. -/

-- §14 — the popcount-Σ and the six-level descent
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
