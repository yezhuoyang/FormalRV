import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.MulSigma.CostWitnesses

/-!
# Cain–Xu resource columns for `mulInPlaceConst` and `cosetPrepFromZero`

This module proves the resource columns of `mulInPlaceConst`, `mulFromLowConst` and
`cosetPrepFromZero`, whose costs are sums over a moving constant (§19). It pins the gadget bodies
and their callees against `cxGadgets` (`mulInPlaceConst_defines`, `cosetPrepFromZero_defines`, ...),
gives the cost witnesses (`mulAccConstCost`, `mulInPlaceCost`, `cosetPrepCost`, ...) and the pricing
lemmas (`*_elab_cost`), matches each `Σ` against the `define` values summand by summand, and welds
the columns `mulInPlaceConst_R_count_parsed_holds`, `mulFromLowConst_R_count_parsed_holds` and
`cosetPrepFromZero_R_count_parsed_holds`, with anti-vacuity witnesses and controls (§19g).

## The `low`-wide family

§19a′-§19c′ (`mulAccConstLow_defines`, `mulAccConstLowCost`, `mulFromLowCost`,
`mulFromLow_at_full_width_is_mulInPlace`, ...) cover the narrower first multiply-accumulate loop of
`cosetPrepFromZero`. They need no new pricing rule, only new witnesses at the wider registers. The
module uses the context lookup `look_n1p` of `Loops/InPlace`.

`MulSigma.CostWitnesses` holds the first part of this development.
-/

open FormalRV.QParamSpec.BasisCostAlgebra
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.Binding
open FormalRV.QParam.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisRail
  (binWeight wgt_eq_binWeight log_eq_of_pow_le draperPSum draperGSum draperCSum)

/-! ### §19d The `define` values — and the `Σ` matched summand by summand -/

theorem toffMulAccConst_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulAccConst")
      = some ("toffMulAccConst", ⟨["b"], [],
          SExpr.mul (.var "b") (.app "toffRelocAdder" [.var "b"])⟩) := rfl

theorem toffMulInPlace_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulInPlace")
      = some ("toffMulInPlace", ⟨["b"], [],
          SExpr.mul (.lit 2) (.app "toffMulAccConst" [.var "b"])⟩) := rfl

/-- The `low`-wide `define`s.  `toffMulAccConstLow` multiplies `toffRelocAdder(b)` by `low`, not
by `b`: the loop narrows, the adder does not. -/
theorem toffMulAccConstLow_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulAccConstLow")
      = some ("toffMulAccConstLow", ⟨["b", "low"], [],
          SExpr.mul (.var "low") (.app "toffRelocAdder" [.var "b"])⟩) := rfl

/-- The second summand is `toffMulAccConst(b)` — full width.  A `define` that narrowed both
would be a different line, and this `rfl` is where the artifact says which one it is. -/
theorem toffMulFromLow_lookup :
    cxDefs.find? (fun p => p.1 == "toffMulFromLow")
      = some ("toffMulFromLow", ⟨["b", "low"], [],
          SExpr.add (.app "toffMulAccConstLow" [.var "b", .var "low"])
                    (.app "toffMulAccConst" [.var "b"])⟩) := rfl

/-- `toffCosetPrep(b, cmm) = 2·b·(cmm + b + 1)`. At `(bits, cm) = (3,2)/(4,2)/(5,2)/(6,3)` the
values are `36`, `56`, `80` and `120`. -/
theorem toffCosetPrep_lookup :
    cxDefs.find? (fun p => p.1 == "toffCosetPrep")
      = some ("toffCosetPrep", ⟨["b", "cmm"], [],
          SExpr.add (.app "toffMulFromLow" [.var "b", .var "cmm"])
                    (.app "toffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffCtrlAddConst_lookup :
    cxDefs.find? (fun p => p.1 == "cliffCtrlAddConst")
      = some ("cliffCtrlAddConst", ⟨["b", "cst"], [],
          SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                    (.app "cliffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffAddConstInto_lookup :
    cxDefs.find? (fun p => p.1 == "cliffAddConstInto")
      = some ("cliffAddConstInto", ⟨["b", "cst"], [],
          SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                    (.app "cliffRelocAdder" [.var "b"])⟩) := rfl

theorem cliffMulAccConst_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulAccConst")
      = some ("cliffMulAccConst", ⟨["b", "cst"], [],
          SExpr.sum "i" (.var "b")
            (.app "cliffCtrlAddConst"
              [.var "b",
               SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

theorem cliffMulInPlace_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulInPlace")
      = some ("cliffMulInPlace", ⟨["b", "cst", "cstInv"], [],
          SExpr.add
            (SExpr.add (.app "cliffMulAccConst" [.var "b", .var "cst"])
                       (.mul (.lit 3) (.var "b")))
            (.app "cliffMulAccConst"
              [.var "b",
               SExpr.mod (.sub (.pow (.lit 2) (.var "b")) (.var "cstInv"))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- The `Σ`'s bound is `low` and the popcount's width is still `b`. -/
theorem cliffMulAccConstLow_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulAccConstLow")
      = some ("cliffMulAccConstLow", ⟨["b", "cst", "low"], [],
          SExpr.sum "i" (.var "low")
            (.app "cliffCtrlAddConst"
              [.var "b",
               SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- …and the Clifford arm narrows on the same loop and only that one: the `3*b` swap cascade and
the second `cliffMulAccConst(b, …)` are unchanged. -/
theorem cliffMulFromLow_lookup :
    cxDefs.find? (fun p => p.1 == "cliffMulFromLow")
      = some ("cliffMulFromLow", ⟨["b", "cst", "cstInv", "low"], [],
          SExpr.add
            (SExpr.add (.app "cliffMulAccConstLow" [.var "b", .var "cst", .var "low"])
                       (.mul (.lit 3) (.var "b")))
            (.app "cliffMulAccConst"
              [.var "b",
               SExpr.mod (.sub (.pow (.lit 2) (.var "b")) (.var "cstInv"))
                 (.pow (.lit 2) (.var "b"))])⟩) := rfl

/-- The middle term is `cliffMulFromLow`, and its `low` argument is `cmm`. -/
theorem cliffCosetPrep_lookup :
    cxDefs.find? (fun p => p.1 == "cliffCosetPrep")
      = some ("cliffCosetPrep", ⟨["b", "cmm", "nn", "ninv", "k"], [],
          SExpr.add
            (SExpr.add (.var "cmm")
              (.app "cliffMulFromLow" [.var "b", .var "nn", .var "ninv", .var "cmm"]))
            (.app "cliffAddConstInto" [.var "b", .var "k"])⟩) := rfl

/-- The `.app` arm at a five-parameter `define`. -/
theorem evalF_app5_unfold (nm p q r s t : String) (bd : SExpr)
    (hlk : cxDefs.find? (fun u => u.1 == nm)
      = some (nm, { params := [p, q, r, s, t], body := bd }))
    (F : Nat) (c : Ctx) (A B C D E : SExpr) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A, B, C, D, E])
      = SExpr.evalF cxDefs F
          { c with vars := (p, SExpr.evalF cxDefs F c A)
                        :: (q, SExpr.evalF cxDefs F c B)
                        :: (r, SExpr.evalF cxDefs F c C)
                        :: (s, SExpr.evalF cxDefs F c D)
                        :: (t, SExpr.evalF cxDefs F c E) :: c.vars } bd := by
  rw [evalF_app_any cxDefs F c nm nm [A, B, C, D, E] _ hlk]; rfl

/-- `toffRelocAdder(A)` / `cliffRelocAdder(A)` at arbitrary argument — §12a's versions are pinned
    to `.var "n"` in `cxCtx`, and the mul chain calls them at `bits`. -/
theorem relocLike_value_at (nm : String) (coef : Nat) (F : Nat) (c : Ctx) (A : SExpr) (nv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["n"], body := SExpr.mul (.lit coef) (.var "n") }))
    (hA : SExpr.evalF cxDefs F c A = ((nv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app nm [A]) = ((coef * nv : ℕ) : ℂ) := by
  rw [evalF_app1_unfold nm "n" _ hlk F c A, hA]
  exact evalF_mul_nat cxDefs F _ _ _ coef nv (evalF_lit_any cxDefs F _ coef)
    (by rw [evalF_var_any]; exact look_n1p c _)

theorem toffMulAccConst_value_at (F : Nat) (c : Ctx) (A : SExpr) (bv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "toffMulAccConst" [A])
      = ((bv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app1_unfold "toffMulAccConst" "b" _ toffMulAccConst_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 1) c1 _ _ bv (2 * bv)
    (by rw [evalF_var_any]; exact l1)
    (relocLike_value_at "toffRelocAdder" 2 F c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

theorem toffMulInPlace_value_at (F : Nat) (c : Ctx) (A : SExpr) (bv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffMulInPlace" [A])
      = ((2 * (bv * (2 * bv)) : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "toffMulInPlace" "b" _ toffMulInPlace_lookup (F + 2) c A, hA]
  set c1 : Ctx := { c with vars := ("b", ((bv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 (bv * (2 * bv))
    (evalF_lit_any cxDefs (F + 2) c1 2)
    (toffMulAccConst_value_at F c1 (.var "b") bv (by rw [evalF_var_any]; exact l1))

theorem toffMulAccConstLow_value_at (F : Nat) (c : Ctx) (A L : SExpr) (bv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 1) c A = ((bv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 1) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 2) c (SExpr.app "toffMulAccConstLow" [A, L])
      = ((lv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app2_unfold "toffMulAccConstLow" "b" "low" _ toffMulAccConstLow_lookup (F + 1) c A L,
      hA, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat cxDefs (F + 1) c1 _ _ lv (2 * bv)
    (by rw [evalF_var_any]; exact l2)
    (relocLike_value_at "toffRelocAdder" 2 F c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

theorem toffMulFromLow_value_at (F : Nat) (c : Ctx) (A L : SExpr) (bv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 2) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "toffMulFromLow" [A, L])
      = ((lv * (2 * bv) + bv * (2 * bv) : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold "toffMulFromLow" "b" "low" _ toffMulFromLow_lookup (F + 2) c A L, hA, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 2) c1 _ _ (lv * (2 * bv)) (bv * (2 * bv))
    (toffMulAccConstLow_value_at F c1 (.var "b") (.var "low") bv lv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2))
    (toffMulAccConst_value_at F c1 (.var "b") bv (by rw [evalF_var_any]; exact l1))

/-- The value of `toffCosetPrep(b, cmm)`. A caller that omitted `cmm` would read
`toffCosetPrep(b, 0)`, a smaller number, because a free name reads as `0`. -/
theorem toffCosetPrep_value_at (F : Nat) (c : Ctx) (A Cm : SExpr) (bv cmv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hCm : SExpr.evalF cxDefs (F + 3) c Cm = ((cmv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "toffCosetPrep" [A, Cm])
      = (((cmv * (2 * bv) + bv * (2 * bv)) + 2 * bv : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "toffCosetPrep" "b" "cmm" _ toffCosetPrep_lookup (F + 3) c A Cm, hA, hCm]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cmm", ((cmv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cmm" = ((cmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat cxDefs (F + 3) c1 _ _ (cmv * (2 * bv) + bv * (2 * bv)) (2 * bv)
    (toffMulFromLow_value_at F c1 (.var "b") (.var "cmm") bv cmv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2))
    (relocLike_value_at "toffRelocAdder" 2 (F + 2) c1 (.var "b") bv toffRelocAdder_lookup
      (by rw [evalF_var_any]; exact l1))

/-- **One proof, two `define`s.**  `cliffCtrlAddConst` and `cliffAddConstInto` have the same
    body — `2·popCount(cst, b) + cliffRelocAdder(b)` — because a controlled constant-add and an
    unconditional one differ in `CX` vs `X`, not in count. -/
theorem cliffAddLike_value_at (nm : String) (F : Nat) (c : Ctx) (A B : SExpr) (bv cv : Nat)
    (hlk : cxDefs.find? (fun q => q.1 == nm)
      = some (nm, { params := ["b", "cst"],
                    body := SExpr.add (.mul (.lit 2) (.app "popCount" [.var "cst", .var "b"]))
                                      (.app "cliffRelocAdder" [.var "b"]) }))
    (hA : SExpr.evalF cxDefs (F + 2) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 2) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app nm [A, B])
      = ((2 * popCount cv bv + 4 * bv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app2_unfold nm "b" "cst" _ hlk (F + 2) c A B, hA, hB]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 2) c1 _ _ (2 * popCount cv bv) (4 * bv) ?_ ?_
  · exact evalF_mul_nat cxDefs (F + 2) c1 _ _ 2 (popCount cv bv)
      (evalF_lit_any cxDefs (F + 2) c1 2)
      (popCount_app_value F c1 (.var "cst") (.var "b") cv bv
        (by rw [evalF_var_any]; exact l2) (by rw [evalF_var_any]; exact l1))
  · exact relocLike_value_at "cliffRelocAdder" 4 (F + 1) c1 (.var "b") bv
      cliffRelocAdder_lookup (by rw [evalF_var_any]; exact l1)

/-- **The `Σ` over the moving constant, evaluated.**  `evalF_sum_nat` reduces the parsed
    `Σ i < b . cliffCtrlAddConst(b, (cst·2^i) mod 2^b)` to a `List.range` fold, `§19d`'s pointwise
    step names its summand, and `sum_map_range_eq_finset_sum` puts it in the `Finset.range` shape
    the cost rail's `mulAccCell` sum already has.  The two rails compute the constant differently —
    `GExpr` in ℕ, `SExpr` through `toI`/`Int.emod` — and `evalF_mod_nat` is what makes them
    agree. -/
theorem cliffMulAccConst_value_at (F : Nat) (c : Ctx) (A B : SExpr) (bv cv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((cv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffMulAccConst" [A, B])
      = ((∑ i ∈ Finset.range bv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app2_unfold "cliffMulAccConst" "b" "cst" _ cliffMulAccConst_lookup (F + 3) c A B,
      hA, hB]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat cxDefs (F + 3) c1 "i" (.var "b")
      (SExpr.app "cliffCtrlAddConst"
        [.var "b", SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
          (.pow (.lit 2) (.var "b"))])
      bv (fun j => 2 * popCount ((cv * 2 ^ j) % 2 ^ bv) bv + 4 * bv)
      (by rw [evalF_var_any, l1]; simp [toN, toI_natCast])
      (fun j _ => by
        refine cliffAddLike_value_at "cliffCtrlAddConst" F (c1.withVar "i" ((j : ℕ) : ℂ))
          (.var "b") _ bv ((cv * 2 ^ j) % 2 ^ bv) cliffCtrlAddConst_lookup
          (by rw [evalF_var_any]; exact hshadow "b" _ (by decide) l1 j) ?_
        refine evalF_mod_nat cxDefs (F + 2) _ _ _ (cv * 2 ^ j) (2 ^ bv) (by positivity) ?_ ?_
        · exact evalF_mul_nat cxDefs (F + 2) _ _ _ cv (2 ^ j)
            (by rw [evalF_var_any]; exact hshadow "cst" _ (by decide) l2 j)
            (evalF_pow_two_var cxDefs (F + 2) _ "i" j
              (by simp [Ctx.withVar, Ctx.lookupVar]))
        · exact evalF_pow_two_var cxDefs (F + 2) _ "b" bv (hshadow "b" _ (by decide) l1 j)),
      sum_map_range_eq_finset_sum]

theorem cliffMulInPlace_value_at (F : Nat) (c : Ctx) (A B C : SExpr) (bv cv civ : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((cv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((civ : ℕ) : ℂ))
    (hle : civ ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffMulInPlace" [A, B, C])
      = ((((mulAccConstCost bv cv).cliff + 3 * bv)
          + (mulAccConstCost bv ((2 ^ bv - civ) % 2 ^ bv)).cliff : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any cxDefs (F + 4) c "cliffMulInPlace" "cliffMulInPlace" [A, B, C] _
        cliffMulInPlace_lookup]
  set c1 : Ctx := { c with vars :=
      (["b", "cst", "cstInv"].zip
        ([A, B, C].map (fun a => SExpr.evalF cxDefs (F + 4) c a))) ++ c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hA]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hB]
  have l3 : c1.lookupVar "cstInv" = ((civ : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hC]
  simp only [mulAcc_cliff]
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    ((∑ i ∈ Finset.range bv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) + 3 * bv)
    (∑ i ∈ Finset.range bv,
      (2 * popCount ((((2 ^ bv - civ) % 2 ^ bv) * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ _ (3 * bv)
      (cliffMulAccConst_value_at F c1 (.var "b") (.var "cst") bv cv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)) ?_
    exact evalF_mul_nat cxDefs (F + 4) c1 _ _ 3 bv (evalF_lit_any cxDefs (F + 4) c1 3)
      (by rw [evalF_var_any]; exact l1)
  · refine cliffMulAccConst_value_at F c1 (.var "b") _ bv ((2 ^ bv - civ) % 2 ^ bv)
      (by rw [evalF_var_any]; exact l1) ?_
    refine evalF_mod_nat cxDefs (F + 3) c1 _ _ (2 ^ bv - civ) (2 ^ bv) (by positivity) ?_ ?_
    · exact evalF_sub_nat cxDefs (F + 3) c1 _ _ (2 ^ bv) civ hle
        (evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1)
        (by rw [evalF_var_any]; exact l3)
    · exact evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1

/-- **The narrowed `Σ` over a moving constant** — the spec-side twin of
    `mulAccConstLow_elab_cost`.  The `Σ`'s bound is `low` and the popcount's width is still `bv`;
    getting that pair the wrong way round is exactly the transcription error the two halves would
    never catch separately. -/
theorem cliffMulAccConstLow_value_at (F : Nat) (c : Ctx) (A B L : SExpr) (bv cv lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 3) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 3) c B = ((cv : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 3) c L = ((lv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 4) c (SExpr.app "cliffMulAccConstLow" [A, B, L])
      = ((∑ i ∈ Finset.range lv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app3_unfold "cliffMulAccConstLow" "b" "cst" "low" _ cliffMulAccConstLow_lookup
        (F + 3) c A B L, hA, hB, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ))
                      :: ("low", ((lv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hshadow : ∀ (s : String) (z : ℂ), ¬ s = "i" → c1.lookupVar s = z →
      ∀ j : Nat, (c1.withVar "i" ((j : ℕ) : ℂ)).lookupVar s = z := by
    intro s z hs hz j
    have hne : ("i" == s) = false := by
      rw [beq_eq_false_iff_ne]; exact fun h => hs h.symm
    simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
    exact hz
  rw [evalF_sum_nat cxDefs (F + 3) c1 "i" (.var "low")
      (SExpr.app "cliffCtrlAddConst"
        [.var "b", SExpr.mod (.mul (.var "cst") (.pow (.lit 2) (.var "i")))
          (.pow (.lit 2) (.var "b"))])
      lv (fun j => 2 * popCount ((cv * 2 ^ j) % 2 ^ bv) bv + 4 * bv)
      (by rw [evalF_var_any, l3]; simp [toN, toI_natCast])
      (fun j _ => by
        refine cliffAddLike_value_at "cliffCtrlAddConst" F (c1.withVar "i" ((j : ℕ) : ℂ))
          (.var "b") _ bv ((cv * 2 ^ j) % 2 ^ bv) cliffCtrlAddConst_lookup
          (by rw [evalF_var_any]; exact hshadow "b" _ (by decide) l1 j) ?_
        refine evalF_mod_nat cxDefs (F + 2) _ _ _ (cv * 2 ^ j) (2 ^ bv) (by positivity) ?_ ?_
        · exact evalF_mul_nat cxDefs (F + 2) _ _ _ cv (2 ^ j)
            (by rw [evalF_var_any]; exact hshadow "cst" _ (by decide) l2 j)
            (evalF_pow_two_var cxDefs (F + 2) _ "i" j
              (by simp [Ctx.withVar, Ctx.lookupVar]))
        · exact evalF_pow_two_var cxDefs (F + 2) _ "b" bv (hshadow "b" _ (by decide) l1 j)),
      sum_map_range_eq_finset_sum]

/-- `hle : cstInv ≤ 2^b` is the block's own `requires cstInv < 2^bits`, for the reason
    `cliffMulInPlace_value_at` records: `SExpr.evalF` subtracts in ℂ, the circuit in ℕ (truncating).
    The second summand is `cliffMulAccConst` at the full width `bv` — the narrowing is
    one-sided on this rail too. -/
theorem cliffMulFromLow_value_at (F : Nat) (c : Ctx) (A B C L : SExpr) (bv cv civ lv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((cv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 4) c C = ((civ : ℕ) : ℂ))
    (hL : SExpr.evalF cxDefs (F + 4) c L = ((lv : ℕ) : ℂ))
    (hle : civ ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "cliffMulFromLow" [A, B, C, L])
      = ((((mulAccConstLowCost bv cv lv).cliff + 3 * bv)
          + (mulAccConstCost bv ((2 ^ bv - civ) % 2 ^ bv)).cliff : ℕ) : ℂ) := by
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app4_unfold "cliffMulFromLow" "b" "cst" "cstInv" "low" _ cliffMulFromLow_lookup
        (F + 4) c A B C L, hA, hB, hC, hL]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cst", ((cv : ℕ) : ℂ))
                      :: ("cstInv", ((civ : ℕ) : ℂ)) :: ("low", ((lv : ℕ) : ℂ))
                      :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cst" = ((cv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "cstInv" = ((civ : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "low" = ((lv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  simp only [mulAccLow_cliff, mulAcc_cliff]
  refine evalF_add_nat cxDefs (F + 4) c1 _ _
    ((∑ i ∈ Finset.range lv, (2 * popCount ((cv * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) + 3 * bv)
    (∑ i ∈ Finset.range bv,
      (2 * popCount ((((2 ^ bv - civ) % 2 ^ bv) * 2 ^ i) % 2 ^ bv) bv + 4 * bv)) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 4) c1 _ _ _ (3 * bv)
      (cliffMulAccConstLow_value_at F c1 (.var "b") (.var "cst") (.var "low") bv cv lv
        (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l2)
        (by rw [evalF_var_any]; exact l4)) ?_
    exact evalF_mul_nat cxDefs (F + 4) c1 _ _ 3 bv (evalF_lit_any cxDefs (F + 4) c1 3)
      (by rw [evalF_var_any]; exact l1)
  · refine cliffMulAccConst_value_at F c1 (.var "b") _ bv ((2 ^ bv - civ) % 2 ^ bv)
      (by rw [evalF_var_any]; exact l1) ?_
    refine evalF_mod_nat cxDefs (F + 3) c1 _ _ (2 ^ bv - civ) (2 ^ bv) (by positivity) ?_ ?_
    · exact evalF_sub_nat cxDefs (F + 3) c1 _ _ (2 ^ bv) civ hle
        (evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1)
        (by rw [evalF_var_any]; exact l3)
    · exact evalF_pow_two_var cxDefs (F + 3) c1 "b" bv l1

theorem cliffCosetPrep_value_at (F : Nat) (c : Ctx) (A B C D E : SExpr)
    (bv cmv nv niv kv : Nat)
    (hA : SExpr.evalF cxDefs (F + 5) c A = ((bv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 5) c B = ((cmv : ℕ) : ℂ))
    (hC : SExpr.evalF cxDefs (F + 5) c C = ((nv : ℕ) : ℂ))
    (hD : SExpr.evalF cxDefs (F + 5) c D = ((niv : ℕ) : ℂ))
    (hE : SExpr.evalF cxDefs (F + 5) c E = ((kv : ℕ) : ℂ))
    (hle : niv ≤ 2 ^ bv) :
    SExpr.evalF cxDefs (F + 6) c (SExpr.app "cliffCosetPrep" [A, B, C, D, E])
      = (((cmv + (mulFromLowCost bv cmv nv niv).cliff)
          + (2 * popCount kv bv + 4 * bv) : ℕ) : ℂ) := by
  rw [show F + 6 = (F + 5) + 1 from rfl,
      evalF_app5_unfold "cliffCosetPrep" "b" "cmm" "nn" "ninv" "k" _ cliffCosetPrep_lookup
        (F + 5) c A B C D E, hA, hB, hC, hD, hE]
  set c1 : Ctx :=
    { c with vars := ("b", ((bv : ℕ) : ℂ)) :: ("cmm", ((cmv : ℕ) : ℂ)) :: ("nn", ((nv : ℕ) : ℂ))
              :: ("ninv", ((niv : ℕ) : ℂ)) :: ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "b" = ((bv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "cmm" = ((cmv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "nn" = ((nv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l4 : c1.lookupVar "ninv" = ((niv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l5 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat cxDefs (F + 5) c1 _ _
    (cmv + (mulFromLowCost bv cmv nv niv).cliff) (2 * popCount kv bv + 4 * bv) ?_ ?_
  · refine evalF_add_nat cxDefs (F + 5) c1 _ _ cmv ((mulFromLowCost bv cmv nv niv).cliff)
      (by rw [evalF_var_any]; exact l2) ?_
    exact cliffMulFromLow_value_at F c1 (.var "b") (.var "nn") (.var "ninv") (.var "cmm")
      bv nv niv cmv
      (by rw [evalF_var_any]; exact l1) (by rw [evalF_var_any]; exact l3)
      (by rw [evalF_var_any]; exact l4) (by rw [evalF_var_any]; exact l2) hle
  · exact cliffAddLike_value_at "cliffAddConstInto" (F + 2) c1 (.var "b") (.var "k") bv kv
      cliffAddConstInto_lookup (by rw [evalF_var_any]; exact l1)
      (by rw [evalF_var_any]; exact l5)

/-! ### §19e The contexts, the parse pins and the spec halves -/

noncomputable def cxCtxM (dim b cst cstInv : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("cst", cst), ("cstInv", cstInv)]

theorem cxCtxM_vars (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("cst", ((cst : ℕ) : ℂ))
      , ("cstInv", ((cstInv : ℕ) : ℂ)) ] := rfl

theorem look_bitsM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

theorem look_cstM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

theorem look_cstInvM (dim b cst cstInv : Nat) :
    (cxCtxM dim b cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxM_vars]

/-- **`low` is one of the four names `mulFromLowConst`'s `resource` line reads.**  `cxCtxM` has no
`low`, so with it `low` would evaluate to `0` and the column would be about an empty first loop.
`mulFromLowConst_refutes_the_full_width_clifford` shows that the count depends on `low`. -/
noncomputable def cxCtxML (dim b low cst cstInv : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("low", low), ("cst", cst), ("cstInv", cstInv)]

theorem cxCtxML_vars (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("low", ((low : ℕ) : ℂ))
      , ("cst", ((cst : ℕ) : ℂ)), ("cstInv", ((cstInv : ℕ) : ℂ)) ] := rfl

theorem look_bitsML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_lowML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "low" = ((low : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_cstML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "cst" = ((cst : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

theorem look_cstInvML (dim b low cst cstInv : Nat) :
    (cxCtxML dim b low cst cstInv).lookupVar "cstInv" = ((cstInv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxML_vars]

noncomputable def cxCtxCP (dim b cm nn ninv k : Nat) : Ctx :=
  ctxOf cxTopReq dim [("bits", b), ("cm", cm), ("N", nn), ("Ninv", ninv), ("kOff", k)]

theorem cxCtxCP_vars (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("cm", ((cm : ℕ) : ℂ))
      , ("N", ((nn : ℕ) : ℂ)), ("Ninv", ((ninv : ℕ) : ℂ)), ("kOff", ((k : ℕ) : ℂ)) ] := rfl

theorem look_bitsCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "bits" = ((b : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_cmCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "cm" = ((cm : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_NCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "N" = ((nn : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_NinvCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "Ninv" = ((ninv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

theorem look_kOffCP (dim b cm nn ninv k : Nat) :
    (cxCtxCP dim b cm nn ninv k).lookupVar "kOff" = ((k : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, cxCtxCP_vars]

/-- Seven keys — `mulInPlaceConst` declares `qubits`, which `specCostOK` reads as `True`. -/
theorem mulInPlaceConst_resource_is_the_parse :
    cxMulInPlaceConstReq.resource =
      [ (ResKey.toffoli, .app "toffMulInPlace" [.var "bits"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulInPlace" [.var "bits"]))
      , (ResKey.clifford, .app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffMulInPlace" [.var "bits"])
          (.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-! The obligation is read off disk by `qparmspec_def`, exactly as `ProgramProof.lean` does for
the other 32.  `mulFromLowConst` is the 33rd `spec` in the artifact; this is its binding. -/
qparmspec_def cxMulFromLowReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "mulFromLowConst"

/-- Seven keys, and four of them mention `low`. -/
theorem mulFromLowConst_resource_is_the_parse :
    cxMulFromLowReq.resource =
      [ (ResKey.toffoli, .app "toffMulFromLow" [.var "bits", .var "low"])
      , (ResKey.t, .mul (.lit 7) (.app "toffMulFromLow" [.var "bits", .var "low"]))
      , (ResKey.clifford,
         .app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffMulFromLow" [.var "bits", .var "low"])
          (.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- `toffCosetPrep` has two arguments, `bits` and `cm`. The `rfl` breaks when the parse changes. -/
theorem cosetPrepFromZero_resource_is_the_parse :
    cxCosetPrepReq.resource =
      [ (ResKey.toffoli, .app "toffCosetPrep" [.var "bits", .var "cm"])
      , (ResKey.t, .mul (.lit 7) (.app "toffCosetPrep" [.var "bits", .var "cm"]))
      , (ResKey.clifford, .app "cliffCosetPrep"
          [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "toffCosetPrep" [.var "bits", .var "cm"])
          (.app "cliffCosetPrep"
            [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"]))
      , (ResKey.qubits, .add (.mul (.lit 3) (.var "bits")) (.lit 1)) ] := rfl

/-- `mulInPlaceConst`'s `resource` column holds. `hle : cstInv ≤ 2^bits` is needed because the
circuit computes `2^bits − cstInv` in ℕ (truncating) and the line computes it in ℂ (not truncating).
The gadget's own `requires cstInv < 2^bits` implies it. -/
theorem mulInPlaceConst_R_count_parsed (dim b cst cstInv : Nat) (hle : cstInv ≤ 2 ^ b) :
    specCostOK cxMulInPlaceConstReq cxDefs 64 (cxCtxM dim b cst cstInv)
      (mulInPlaceCost b cst cstInv) := by
  intro key val hmem
  rw [mulInPlaceConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxM dim b cst cstInv)
      (SExpr.app "toffMulInPlace" [.var "bits"])
        = (((mulInPlaceCost b cst cstInv).toff : ℕ) : ℂ) := by
    rw [mulInPlace_toff, show (64 : Nat) = 61 + 3 from rfl]
    exact toffMulInPlace_value_at 61 _ (.var "bits") b
      (by rw [evalF_var_any]; exact look_bitsM dim b cst cstInv)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxM dim b cst cstInv)
      (SExpr.app "cliffMulInPlace" [.var "bits", .var "cst", .var "cstInv"])
        = (((mulInPlaceCost b cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulInPlace_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") b cst cstInv
      (by rw [evalF_var_any]; exact look_bitsM dim b cst cstInv)
      (by rw [evalF_var_any]; exact look_cstM dim b cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvM dim b cst cstInv) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).toff) htoff
  · refine toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, mulInPlace_t, mulInPlace_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (mulInPlaceCost b cst cstInv).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

/-- **`mulFromLowConst`'s `resource` column holds.**  Five of the seven declared keys are
    the five `specCostOK` constrains (`toffoli`, `t`, `clifford`, `rot`, `meas`); `ops` and `qubits`
    read as `True` and are the two closing `trivial`s.  `hle : cstInv ≤ 2^b` is the block's own
    `requires cstInv < 2^bits` carried, for the ℕ-vs-ℂ subtraction reason §19d records. -/
theorem mulFromLowConst_R_count_parsed (dim b low cst cstInv : Nat) (hle : cstInv ≤ 2 ^ b) :
    specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv)
      (mulFromLowCost b low cst cstInv) := by
  intro key val hmem
  rw [mulFromLowConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "toffMulFromLow" [.var "bits", .var "low"])
        = (((mulFromLowCost b low cst cstInv).toff : ℕ) : ℂ) := by
    rw [mulFromLow_toff, show (64 : Nat) = 61 + 3 from rfl]
    exact toffMulFromLow_value_at 61 _ (.var "bits") (.var "low") b low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
        = (((mulFromLowCost b low cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulFromLow_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") (.var "low")
      b cst cstInv low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).toff) htoff
  · refine toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, mulFromLow_t, mulFromLow_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

theorem cosetPrepFromZero_R_count_parsed (dim b cm nn ninv k : Nat) (hle : ninv ≤ 2 ^ b) :
    specCostOK cxCosetPrepReq cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (cosetPrepCost b cm nn ninv k) := by
  intro key val hmem
  rw [cosetPrepFromZero_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have htoff : SExpr.evalF cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (SExpr.app "toffCosetPrep" [.var "bits", .var "cm"])
        = (((cosetPrepCost b cm nn ninv k).toff : ℕ) : ℂ) := by
    rw [cosetPrep_toff, show (64 : Nat) = 60 + 4 from rfl]
    exact toffCosetPrep_value_at 60 _ (.var "bits") (.var "cm") b cm
      (by rw [evalF_var_any]; exact look_bitsCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_cmCP dim b cm nn ninv k)
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxCP dim b cm nn ninv k)
      (SExpr.app "cliffCosetPrep" [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff"])
        = (((cosetPrepCost b cm nn ninv k).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 58 + 6 from rfl]
    exact cliffCosetPrep_value_at 58 _ (.var "bits") (.var "cm") (.var "N") (.var "Ninv")
      (.var "kOff") b cm nn ninv k
      (by rw [evalF_var_any]; exact look_bitsCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_cmCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_NCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_NinvCP dim b cm nn ninv k)
      (by rw [evalF_var_any]; exact look_kOffCP dim b cm nn ninv k) hle
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).toff) htoff
  · refine toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).t) ?_
    rw [evalF_mul_any, evalF_lit_any, htoff, cosetPrep_t, cosetPrep_toff]
    push_cast; ring
  · exact toI_of_natCast_eq (m := (cosetPrepCost b cm nn ninv k).cliff) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial
  · trivial

/-! ### §19f The columns, welded -/

theorem mulInPlaceConst_R_count_parsed_holds (dim b cst cstInv : Nat) (env : VarEnv) (off : Nat)
    (bitsE cstE cstInvE regE accE addE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hcE : cstE.eval env [] = cst)
    (hiE : cstInvE.eval env [] = cstInv) (hle : cstInv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 17) env
        (Circ.call "mulInPlaceConst" [bitsE, cstE, cstInvE, regE, accE, addE] m))
      cxMulInPlaceConstReq cxDefs 64 (cxCtxM dim b cst cstInv) :=
  Meaning.SpecCost.intro
    (mulInPlaceConst_elab_cost env env off bitsE cstE cstInvE regE accE addE m hm b cst cstInv
      hbE hcE hiE)
    (mulInPlaceConst_R_count_parsed dim b cst cstInv hle)

/-- **`mulFromLowConst`'s column, welded.**  The subject is the elaborated call at
    polymorphic fuel `off + 17`, and the obligation is the artifact's own line. -/
theorem mulFromLowConst_R_count_parsed_holds (dim b low cst cstInv : Nat) (env : VarEnv)
    (off : Nat) (bitsE lowE cstE cstInvE regE accE addE : GExpr) (m : MapExpr)
    (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hlE : lowE.eval env [] = low)
    (hcE : cstE.eval env [] = cst) (hiE : cstInvE.eval env [] = cstInv)
    (hle : cstInv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 17) env
        (Circ.call "mulFromLowConst" [bitsE, lowE, cstE, cstInvE, regE, accE, addE] m))
      cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv) :=
  Meaning.SpecCost.intro
    (mulFromLowConst_elab_cost env env off bitsE lowE cstE cstInvE regE accE addE m hm
      b low cst cstInv hbE hlE hcE hiE)
    (mulFromLowConst_R_count_parsed dim b low cst cstInv hle)

theorem cosetPrepFromZero_R_count_parsed_holds (dim b cm nn ninv k : Nat) (env : VarEnv)
    (off : Nat) (bitsE cmE nnE ninvE kE regE accE addE : GExpr) (m : MapExpr)
    (hm : m.isId = true)
    (hbE : bitsE.eval env [] = b) (hcmE : cmE.eval env [] = cm)
    (hnE : nnE.eval env [] = nn) (hiE : ninvE.eval env [] = ninv)
    (hkE : kE.eval env [] = k) (hle : ninv ≤ 2 ^ b) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 20) env
        (Circ.call "cosetPrepFromZero" [bitsE, cmE, nnE, ninvE, kE, regE, accE, addE] m))
      cxCosetPrepReq cxDefs 64 (cxCtxCP dim b cm nn ninv k) :=
  Meaning.SpecCost.intro
    (cosetPrepFromZero_elab_cost env env off bitsE cmE nnE ninvE kE regE accE addE m hm
      b cm nn ninv k hbE hcmE hnE hiE hkE)
    (cosetPrepFromZero_R_count_parsed dim b cm nn ninv k hle)

/-! ### §19g Anti-vacuity and the controls

`mulInPlaceConst`'s `requires` is `0 < bits ∧ cst·cstInv mod 2^bits = 1 ∧ cstInv < 2^bits ∧
cst < 2^bits ∧ regBase + bits ≤ accBase ∧ accBase + bits ≤ addBase ∧ addBase + bits + 1 ≤ dim`.
At `bits = 3, cst = 3, cstInv = 3, regBase = 0, accBase = 4, addBase = 8, dim = 64`:
`0 < 3`; `3·3 mod 8 = 1` (a genuine modular inverse, not a degenerate `cst = 1`);
`3 < 8`; `3 < 8`; `0 + 3 = 3 ≤ 4`; `4 + 3 = 7 ≤ 8`; `8 + 3 + 1 = 12 ≤ 64`. -/

theorem mulInPlaceConst_column_is_satisfiable :
    SpecCost [("bits", 3), ("cst", 3), ("cstInv", 3)] []
      (elabAt cxGadgets [] (0 + 17) [("bits", 3), ("cst", 3), ("cstInv", 3)]
        (Circ.call "mulInPlaceConst"
          [.var "bits", .var "cst", .var "cstInv", .lit 0, .lit 4, .lit 8] MapExpr.idM))
      cxMulInPlaceConstReq cxDefs 64 (cxCtxM 64 3 3 3) :=
  mulInPlaceConst_R_count_parsed_holds 64 3 3 3 [("bits", 3), ("cst", 3), ("cstInv", 3)] 0
    (.var "bits") (.var "cst") (.var "cstInv") (.lit 0) (.lit 4) (.lit 8) MapExpr.idM
    rfl rfl rfl rfl (by norm_num)

/-- …and `cosetPrepFromZero` at `cm = 2 < bits = 3`, so the Hadamard band is a proper sub-band
    of the register.  `kOff = 1 < N = 3`, `N mod 2 = 1`, `N·Ninv mod 8 = 1`. -/
theorem cosetPrepFromZero_column_is_satisfiable :
    SpecCost [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)] []
      (elabAt cxGadgets [] (0 + 20) [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)]
        (Circ.call "cosetPrepFromZero"
          [.var "bits", .var "cm", .var "N", .var "Ninv", .var "kOff", .lit 0, .lit 4, .lit 8]
          MapExpr.idM))
      cxCosetPrepReq cxDefs 64 (cxCtxCP 64 3 2 3 3 1) :=
  cosetPrepFromZero_R_count_parsed_holds 64 3 2 3 3 1
    [("bits", 3), ("cm", 2), ("N", 3), ("Ninv", 3), ("kOff", 1)] 0
    (.var "bits") (.var "cm") (.var "N") (.var "Ninv") (.var "kOff") (.lit 0) (.lit 4) (.lit 8)
    MapExpr.idM rfl rfl rfl rfl rfl rfl (by norm_num)

/-- **Every `requires` conjunct of `mulFromLowConst`, checked numerically.**  At `bits = 3,
    low = 2, cst = 3, cstInv = 3, regBase = 0, accBase = 4, addBase = 8`, `dim = 64`:
    `0 < 3`; `0 < 2`; `2 ≤ 3`; `3·3 % 8 = 9 % 8 = 1` (a genuine inverse pair, not `1·1`);
    `3 < 8`; `3 < 8`; `0 + 3 = 3 ≤ 4`; `4 + 3 = 7 ≤ 8`; `8 + 3 + 1 = 12 ≤ 64`.
    And the `∀ x < 2^low` binder is inhabited — `2^2 = 4 > 0`, so `x = 0` is admissible. -/
theorem mulFromLowConst_column_is_satisfiable :
    SpecCost [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)] []
      (elabAt cxGadgets [] (0 + 17) [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)]
        (Circ.call "mulFromLowConst"
          [.var "bits", .var "low", .var "cst", .var "cstInv", .lit 0, .lit 4, .lit 8]
          MapExpr.idM))
      cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3) :=
  mulFromLowConst_R_count_parsed_holds 64 3 2 3 3
    [("bits", 3), ("low", 2), ("cst", 3), ("cstInv", 3)] 0
    (.var "bits") (.var "low") (.var "cst") (.var "cstInv") (.lit 0) (.lit 4) (.lit 8)
    MapExpr.idM rfl rfl rfl rfl rfl (by norm_num)

/-- …and the `requires` conjuncts themselves, as a decidable proposition rather than a comment. -/
theorem mulFromLowConst_requires_holds_at_the_witness :
    0 < 3 ∧ 0 < 2 ∧ 2 ≤ 3 ∧ (3 * 3) % 2 ^ 3 = 1 ∧ 3 < 2 ^ 3 ∧ 3 < 2 ^ 3
      ∧ 0 + 3 ≤ 4 ∧ 4 + 3 ≤ 8 ∧ 8 + 3 + 1 ≤ 64 ∧ 0 < 2 ^ 2 := by decide

/-- And the number is not `0`, and it is smaller than `mulInPlaceConst`'s at the same width —
    `30` Toffoli against `36`, which is the whole content of the narrowing.  Byte-for-byte the
    same vector `FormalRV/Audit/GidneyEkera2021/Resource/Logical/Summary/ResourceProof.lean` §16
    measures for its twin. -/
theorem mulFromLowConst_circuit_costs_thirty_toffoli :
    Circ.cost? [] []
      (elabAt cxGadgets [] 17 []
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 210, toff := 30, cliff := 85 } := rfl

theorem mulFromLowConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "mulFromLowConst"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

/-- **The column can refuse, and `low` is one of the things it refuses on.**  Stated at an
    arbitrary `Cost`, so it is about the column and not one unlucky number. -/
theorem mulFromLowConst_refutes_a_wrong_clifford (dim b low cst cstInv : Nat)
    (hle : cstInv ≤ 2 ^ b) (kc : Cost)
    (hk : kc.cliff ≠ (mulFromLowCost b low cst cstInv).cliff) :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML dim b low cst cstInv) kc := by
  intro h
  have hcliff : SExpr.evalF cxDefs 64 (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow" [.var "bits", .var "cst", .var "cstInv", .var "low"])
        = (((mulFromLowCost b low cst cstInv).cliff : ℕ) : ℂ) := by
    rw [show (64 : Nat) = 59 + 5 from rfl]
    exact cliffMulFromLow_value_at 59 _ (.var "bits") (.var "cst") (.var "cstInv") (.var "low")
      b cst cstInv low
      (by rw [evalF_var_any]; exact look_bitsML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_cstInvML dim b low cst cstInv)
      (by rw [evalF_var_any]; exact look_lowML dim b low cst cstInv) hle
  have hmem : (ResKey.clifford,
      SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])
      ∈ cxMulFromLowReq.resource := by
    rw [mulFromLowConst_resource_is_the_parse]; simp
  have h2 : ((kc.cliff : ℕ) : ℤ) = toI (SExpr.evalF cxDefs 64
      (cxCtxML dim b low cst cstInv)
      (SExpr.app "cliffMulFromLow"
        [SExpr.var "bits", SExpr.var "cst", SExpr.var "cstInv", SExpr.var "low"])) :=
    h _ _ hmem
  rw [← toI_of_natCast_eq (m := (mulFromLowCost b low cst cstInv).cliff) hcliff] at h2
  exact hk (by exact_mod_cast h2)

/-- And the control is inhabited — at `(3,2,3,3)` the true value is `85`, so `84` is rejected. -/
theorem mulFromLowConst_refutes_eightyfour :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3) { cliff := 84 } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num) { cliff := 84 } (by decide)

/-- The full-width Clifford count is refuted for the narrow gadget. At the same
`(bits, cst, cstInv)`, `mulInPlaceConst` has `99` Cliffords and `mulFromLowConst` at `low = 2` has
`85`, so the `low` in the `Σ` bound changes the column. It also shows that `low` is bound in
`cxCtxML`: a free `low` reads as `0` and gives `53` (`mulFromLow_cliffords_at_three`). -/
theorem mulFromLowConst_refutes_the_full_width_clifford :
    ¬ specCostOK cxMulFromLowReq cxDefs 64 (cxCtxML 64 3 2 3 3)
        { cliff := (mulInPlaceCost 3 3 3).cliff } :=
  mulFromLowConst_refutes_a_wrong_clifford 64 3 2 3 3 (by norm_num)
    { cliff := (mulInPlaceCost 3 3 3).cliff } (by decide)

/-- …and the three numbers that verdict rests on, so they are not hearsay: the narrow Clifford
    count, the full-width one, and the `low = 0` reading a free name would have produced. -/
theorem mulFromLow_cliffords_at_three :
    (mulFromLowCost 3 2 3 3).cliff = 85 ∧ (mulInPlaceCost 3 3 3).cliff = 99
      ∧ (mulFromLowCost 3 0 3 3).cliff = 53
      ∧ (mulFromLowCost 3 2 3 3).toff = 30 ∧ (mulInPlaceCost 3 3 3).toff = 36 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [mulFromLow_toff]
  · rw [mulInPlace_toff]

theorem mulInPlaceConst_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

theorem cosetPrepFromZero_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = none := rfl

/-- The moving constant really moves, and the Clifford count really depends on it.
    At `bits = 3, cst = 3` the three trips run at `3, 6, 4`, whose popcounts are `2, 2, 1` — not
    constant.  A proof that had used `cost_call_forRange_const` would have been about a circuit
    this one is not. -/
theorem the_moving_constant_moves :
    ((3 * 2 ^ 0) % 2 ^ 3, (3 * 2 ^ 1) % 2 ^ 3, (3 * 2 ^ 2) % 2 ^ 3) = (3, 6, 4)
      ∧ (popCount 3 3, popCount 6 3, popCount 4 3) = (2, 2, 1) :=
  ⟨by decide, by decide⟩

/-- …and the resulting sums are the numbers the circuit prices to at `bits = 3`:
    `mulAccConst(3,3)` is `46` Cliffords and `mulInPlaceConst(3,3,3)` is `46 + 9 + 44 = 99`. -/
theorem mul_cliffords_at_three :
    (mulAccConstCost 3 3).cliff = 46 ∧ (mulInPlaceCost 3 3 3).cliff = 99
      ∧ (mulInPlaceCost 3 3 3).toff = 36 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [mulInPlace_toff]

theorem mulInPlaceConst_at_seventeen_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 17 []
        (Circ.call "mulInPlaceConst"
          [.lit 3, .lit 3, .lit 3, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 99 } := rfl

/-- The cost at `(bits, cm) = (3, 2)` is `{ t := 252, toff := 36, cliff := 101 }`, and
`2·b·(cm+b+1) = 2·3·6 = 36` is `toffCosetPrep` there. -/
theorem cosetPrepFromZero_at_twenty_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 20 []
        (Circ.call "cosetPrepFromZero"
          [.lit 3, .lit 2, .lit 3, .lit 3, .lit 1, .lit 0, .lit 4, .lit 8] MapExpr.idM))
      = some { t := 252, toff := 36, cliff := 101 } := rfl

/-- …and the new closed form checked at a second width, so the `cm` in the Toffoli column is a
    two-parameter fact and not one lucky point. -/
theorem cosetPrep_toff_at_two_widths :
    (cosetPrepCost 3 2 3 3 1).toff = 36 ∧ (cosetPrepCost 4 2 3 3 1).toff = 56 := by
  refine ⟨?_, ?_⟩ <;> rw [cosetPrep_toff]

end FormalRV.Audit.CainXu2026.ResourceProof
