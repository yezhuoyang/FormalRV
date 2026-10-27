import FormalRV.Audit.GidneyEkera2021.Resource.Logical.Gadgets.Loops

/-!
# The GE2021 composition chain, root to modular exponentiation

This module carries the GE2021 resource lane's composition chain (§19-§23):

- §19 `ge2021Unlookup`, the root of the chain: five calls, right-nested, with its column
  `ge2021Unlookup_R_count_parsed_holds`;
- §20 `gLaRunwayAt`, the lookup-addition and the first column over two tables
  (`gLaRunwayAt_R_count_parsed_holds`);
- §21 `gLaRwAtLoaded`, pure composition;
- §22 `gMultiplyAddRwLoaded`, the Σ-fold: a loop whose cell is a call with a moving argument;
- §23 `gModExpIdealLoaded`, the modular-exponentiation chain, with its `define` pins, cost witnesses and
  parse pin (`gModExpIdealLoaded_resource_is_the_parse`).

§21-§23 give concrete resource examples and negative controls (for example
`gModExpIdealLoaded_sees_the_table`); the parsed `_R_count_parsed_holds` columns of this module are those of
§19 and §20. The `Ctx`-general value lemmas each level needs are stated where they are first needed (§19b,
§20a) rather than hoisted, because each is proved by the `evalF` unfolding of its own `define` and reads
nothing else.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! Shared width evaluation for gadget assertions and program resource formulas. -/

def regWidthN (b g p : Nat) : Nat := (b + g - 1) / g * (p + 1)

theorem regWidth_value_gen (F : Nat) (c : Ctx) (BE GE PE : SExpr) (b g p : Nat)
    (hbg : 1 ≤ b + g)
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "regWidth" [BE, GE, PE])
      = ((regWidthN b g p : ℕ) : ℂ) := by
  simp only [regWidthN]
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app3_unfold "regWidth" "bits" "gSep" "pieceLen" _ regWidth_lookup (F + 2) c BE GE PE,
      hB (F + 2), hG (F + 2), hP (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "pieceLen" = ((p : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hright : SExpr.evalF geDefs (F + 2) c1 (.add (.var "pieceLen") (.lit 1))
      = ((p + 1 : ℕ) : ℂ) :=
    evalF_add_nat geDefs (F + 2) c1 _ _ p 1 (by rw [evalF_var_any]; exact l3)
      (evalF_lit_any geDefs (F + 2) c1 1)
  have hpc : SExpr.evalF geDefs (F + 2) c1 (.app "pieceCount" [.var "bits", .var "gSep"])
      = (((b + g - 1) / g : ℕ) : ℂ) := by
    rw [show F + 2 = (F + 1) + 1 from rfl,
        evalF_app2_unfold "pieceCount" "bits" "gSep" _ pieceCount_lookup (F + 1) c1
          (.var "bits") (.var "gSep")]
    rw [evalF_var_any, evalF_var_any, l1, l2]
    set c2 : Ctx :=
      { c1 with vars := ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ)) :: c1.vars } with hc2
    have m1 : c2.lookupVar "bits" = ((b : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    have m2 : c2.lookupVar "gSep" = ((g : ℕ) : ℂ) := by simp [hc2, Ctx.lookupVar]
    rw [show F + 1 = F + 1 from rfl,
        evalF_app2_unfold "ceilDiv" "x" "y" _ ceilDiv_lookup F c2 (.var "bits") (.var "gSep")]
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
  exact evalF_mul_nat geDefs (F + 2) c1 _ _ ((b + g - 1) / g) (p + 1) hpc hright

/-! ## §19 `ge2021Unlookup` — **THE ROOT OF THE REMAINING CHAIN**

§10′ names this the only open LEAF: `gLaRunwayAt` → `gLaRwAtLoaded` → `gMultiplyAddRwLoaded` →
`gModExpIdealLoaded` → `ge2021Ideal` are all downstream of it.  Nothing here is blocked on a rule.

## WHAT IS NEW, AND WHAT IS NOT

The direct circuit cost lemmas for powerProductRelease and ge2021UnlookPhaseup are reused
here. Both gadgets have source spec blocks. Resource composition uses cost_seq over
powerProduct (twice), the release/phaseup cost lemmas, and the phaseup's release loop followed by
its one `maskedPhaseParity` call. These cost equations alone do not discharge their quantum
columns.

## THE TRANSCRIPTION COST §10′ NAMED, PAID

`toffPP_value` / `cliffPP_value` (§12) are stated at `geCtxK`, a ONE-NAME context, and
`ge2021Unlookup`'s line reaches them at the ARGUMENT `halfLo(w)` rather than at a bare `.var "k"`.
So §19b re-derives them `Ctx`-GENERALLY, with the argument an arbitrary `SExpr` carrying a value
hypothesis — the shape `cliffCtrlAdd_shape_value` and `relocAdder_coef_value` already had.

## The circuit and resource-expression domains

The powerProduct circuit cost theorem needs a positive width. Since ge2021Unlookup splits
its address into two halves, its circuit theorem needs 2 ≤ w; the current source requires
1 < w, matching that domain. The resource-expression identity remains general:
ge2021Unlookup_elab_cost carries hw2, while ge2021Unlookup_R_count_parsed does not.

## THE FUEL, COMPUTED FROM THE PARSED BODIES (not guessed, and not "raised until stable")

  * `powerProductRelease_elab_cost` at `f + 10` — `call`, `seq`, two `forRange`s, `seq`, `seq`,
    `cif`, `seq`, `ctrl`, `Rz`;
  * `ge2021UnlookPhaseup_elab_cost` at `f + 12` — `call`, `seq`, then the release loop and
    `maskedPhaseParity` at `f + 10`;
  * `ge2021Unlookup_elab_cost` at `f + 16`, the five sub-calls at `f + 7`, `f + 6`, `f`, `f + 1`,
    `f + 1`.
`16` clears the measured floor of `14` (`GE2021FuelLadder.lean`, constant in `w`) with margin 2.
And the floor matters only for MEASURING: these lemmas PROVE the cost, so an under-fuelled
plausible-wrong-number cannot survive them.

## NO TABLE

The phase grid is one record parity per cell, charged once (§13), so `czUnlookup` is
`2^halfLo(w)·2^halfHi(w)` and the column reads no table. -/

/-! ### §19a THE CONTEXT — `W`, `w`, `tOff` -/

noncomputable def geCtxU (dim Wv wv tOffv : Nat) : Ctx :=
  ctxOf geTopReq dim [("W", Wv), ("w", wv), ("tOff", tOffv)]

theorem geCtxU_vars (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem lookU_W (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_w (dim Wv wv tOffv : Nat) :
    (geCtxU dim Wv wv tOffv).lookupVar "w" = ((wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

/-! ### §19b THE `Ctx`-GENERAL VALUE LEMMAS — §12's two, and the four the halves reach -/

theorem halfLo_lookup :
    geDefs.find? (fun p => p.1 == "halfLo")
      = some ("halfLo", { params := ["w"], body := SExpr.fdiv (.var "w") (.lit 2) }) := rfl

theorem halfHi_lookup :
    geDefs.find? (fun p => p.1 == "halfHi")
      = some ("halfHi",
              { params := ["w"],
                body := SExpr.sub (.var "w") (.fdiv (.var "w") (.lit 2)) }) := rfl

theorem cliffPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "cliffPPRelease")
      = some ("cliffPPRelease",
              { params := ["k"],
                body := SExpr.add (.add (.mul (.lit 5) (.app "toffPP" [.var "k"])) (.var "k"))
                                  (.lit 1) }) := rfl

theorem measPPRelease_lookup :
    geDefs.find? (fun p => p.1 == "measPPRelease")
      = some ("measPPRelease",
              { params := ["k"], body := SExpr.app "toffPP" [.var "k"] }) := rfl

theorem toffPhaseup_lookup :
    geDefs.find? (fun p => p.1 == "toffPhaseup")
      = some ("toffPhaseup",
              { params := ["w"],
                body := SExpr.add (.app "toffPP" [.app "halfLo" [.var "w"]])
                                  (.app "toffPP" [.app "halfHi" [.var "w"]]) }) := rfl

theorem czUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "czUnlookup")
      = some ("czUnlookup",
              { params := ["W", "w", "tOff"],
                body := SExpr.mul (.pow (.lit 2) (.app "halfLo" [.var "w"]))
                          (.pow (.lit 2) (.app "halfHi" [.var "w"])) }) := rfl

theorem cliffUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "cliffUnlookup")
      = some ("cliffUnlookup",
              { params := ["W", "w", "tOff"],
                body :=
                  SExpr.add
                    (.add
                      (.add
                        (.add
                          (.add (.mul (.lit 2) (.var "W"))
                                (.app "cliffPP" [.app "halfLo" [.var "w"]]))
                          (.app "cliffPP" [.app "halfHi" [.var "w"]]))
                        (.app "cliffPPRelease" [.app "halfLo" [.var "w"]]))
                      (.app "cliffPPRelease" [.app "halfHi" [.var "w"]]))
                    (.mul (.lit 3)
                      (.app "czUnlookup" [.var "W", .var "w", .var "tOff"])) }) := rfl

theorem measUnlookup_lookup :
    geDefs.find? (fun p => p.1 == "measUnlookup")
      = some ("measUnlookup",
              { params := ["W", "w"],
                body := SExpr.add
                          (.add (.var "W") (.app "measPPRelease" [.app "halfLo" [.var "w"]]))
                          (.app "measPPRelease" [.app "halfHi" [.var "w"]]) }) := rfl

/-- `2 ^ A` at an ARBITRARY exponent expression — `evalF_pow_two_var` only sees a `.var`, and
    `czUnlookup` raises `2` to an `.app`. -/
private theorem evalF_pow_two_gen (F : Nat) (c : Ctx) (A : SExpr) (e : Nat)
    (hA : SExpr.evalF geDefs F c A = ((e : ℕ) : ℂ)) :
    SExpr.evalF geDefs F c (.pow (.lit 2) A) = ((2 ^ e : ℕ) : ℂ) := by
  rw [evalF_pow_any, evalF_lit_any, hA, toI_natCast, zpow_natCast]
  push_cast; ring

theorem halfLo_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfLo" [A]) = ((wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfLo" "w" _ halfLo_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 2)

theorem halfHi_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfHi" [A]) = ((wv - wv / 2 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "halfHi" "w" _ halfHi_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_sub_nat geDefs F c1 _ _ wv (wv / 2) (Nat.div_le_self wv 2)
    (by rw [evalF_var_any]; exact l1)
    (evalF_fdiv_nat geDefs F c1 _ _ wv 2 (by rw [evalF_var_any]; exact l1)
      (evalF_lit_any geDefs F c1 2))

/-- §12's `toffPP_value`, `Ctx`-GENERAL and at an arbitrary argument.  Carries NO hypothesis on
`kv`: `kv + 1 ≤ 2 ^ kv` holds at `0` too. -/
theorem toffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "toffPP" [A]) = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPP" "k" _ toffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have hle : kv + 1 ≤ 2 ^ kv := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h1 : SExpr.evalF geDefs F c1 (.sub (.pow (.lit 2) (.var "k")) (.var "k"))
      = ((2 ^ kv - kv : ℕ) : ℂ) :=
    evalF_sub_nat geDefs F c1 _ _ (2 ^ kv) kv (by omega)
      (evalF_pow_two_var geDefs F c1 "k" kv l1) (by rw [evalF_var_any]; exact l1)
  exact evalF_sub_nat geDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega) h1
    (evalF_lit_any geDefs F c1 1)

theorem cliffPP_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs F c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "cliffPP" [A]) = ((kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPP" "k" _ cliffPP_lookup F c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs F c1 _ _ kv 1 (by rw [evalF_var_any]; exact l1)
    (evalF_lit_any geDefs F c1 1)

theorem cliffPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "cliffPPRelease" [A])
      = ((5 * (2 ^ kv - kv - 1) + kv + 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "cliffPPRelease" "k" _ cliffPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1) + kv) 1 ?_
    (evalF_lit_any geDefs (F + 1) c1 1)
  refine evalF_add_nat geDefs (F + 1) c1 _ _ (5 * (2 ^ kv - kv - 1)) kv ?_
    (by rw [evalF_var_any]; exact l1)
  exact evalF_mul_nat geDefs (F + 1) c1 _ _ 5 (2 ^ kv - kv - 1)
    (evalF_lit_any geDefs (F + 1) c1 5)
    (toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1))

theorem measPPRelease_value_gen (F : Nat) (c : Ctx) (A : SExpr) (kv : Nat)
    (hA : SExpr.evalF geDefs (F + 1) c A = ((kv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 2) c (SExpr.app "measPPRelease" [A])
      = ((2 ^ kv - kv - 1 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "measPPRelease" "k" _ measPPRelease_lookup (F + 1) c A, hA]
  set c1 : Ctx := { c with vars := ("k", ((kv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  exact toffPP_value_gen F c1 (.var "k") kv (by rw [evalF_var_any]; exact l1)

/-- the phase grid's `CZ` count: one per cell -/
def czUnlookN (kL kH : Nat) : Nat := 2 ^ kL * 2 ^ kH

theorem czUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (wv : Nat)
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "czUnlookup" [WE, WW, TO])
      = ((czUnlookN (wv / 2) (wv - wv / 2) : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czUnlookup" "W" "w" "tOff" _ czUnlookup_lookup (F + 3) c WE WW TO,
      hw (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("W", SExpr.evalF geDefs (F + 3) c WE) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", SExpr.evalF geDefs (F + 3) c TO) :: c.vars } with hc1
  have lw : SExpr.evalF geDefs (F + 1) c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_mul_nat geDefs (F + 3) c1 _ _ (2 ^ (wv / 2)) (2 ^ (wv - wv / 2))
    (evalF_pow_two_gen (F + 3) c1 _ (wv / 2) (halfLo_value (F + 2) c1 _ wv
      (by rw [evalF_var_any]; simp [hc1, Ctx.lookupVar])))
    (evalF_pow_two_gen (F + 3) c1 _ (wv - wv / 2) (halfHi_value (F + 2) c1 _ wv
      (by rw [evalF_var_any]; simp [hc1, Ctx.lookupVar])))

/-- the `clifford` line's ℕ value, SPELLED IN THE `define`'s OWN LEFT-ASSOCIATED ORDER. -/
def cliffUnlookN (Wv wv : Nat) : Nat :=
  2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
    + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
    + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1)
    + 3 * czUnlookN (wv / 2) (wv - wv / 2)

def measUnlookN (Wv wv : Nat) : Nat :=
  Wv + (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

def toffPhaseupN (wv : Nat) : Nat :=
  (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)

theorem toffPhaseup_value (F : Nat) (c : Ctx) (A : SExpr) (wv : Nat)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "toffPhaseup" [A])
      = ((toffPhaseupN wv : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "toffPhaseup" "w" _ toffPhaseup_lookup (F + 2) c A, hA (F + 2)]
  set c1 : Ctx := { c with vars := ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  exact evalF_add_nat geDefs (F + 2) c1 _ _ _ _
    (toffPP_value_gen (F + 1) c1 _ (wv / 2) (halfLo_value F c1 _ wv (l1 F)))
    (toffPP_value_gen (F + 1) c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (l1 F)))

theorem measUnlookup_value (F : Nat) (c : Ctx) (WE WW : SExpr) (Wv wv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "measUnlookup" [WE, WW])
      = ((measUnlookN Wv wv : ℕ) : ℂ) := by
  rw [evalF_app2_unfold "measUnlookup" "W" "w" _ measUnlookup_lookup (F + 2) c WE WW,
      hW (F + 2), hw (F + 2)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 2) c1 _ _
    (Wv + (2 ^ (wv / 2) - wv / 2 - 1)) (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ?_ ?_
  · exact evalF_add_nat geDefs (F + 2) c1 _ _ Wv (2 ^ (wv / 2) - wv / 2 - 1) (lW (F + 2))
      (measPPRelease_value_gen F c1 _ (wv / 2) (halfLo_value F c1 _ wv (lw F)))
  · exact measPPRelease_value_gen F c1 _ (wv - wv / 2) (halfHi_value F c1 _ wv (lw F))

set_option maxHeartbeats 1000000 in
theorem cliffUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv : Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffUnlookup" [WE, WW, TO])
      = ((cliffUnlookN Wv wv : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffUnlookup" "W" "w" "tOff" _ cliffUnlookup_lookup (F + 4) c WE WW TO,
      hW (F + 4), hw (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", SExpr.evalF geDefs (F + 4) c TO) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
      + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
      + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1))
    (3 * czUnlookN (wv / 2) (wv - wv / 2)) ?_ ?_
  · refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
        + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1))
      (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv - wv / 2)
        (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1))
      (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1) ?_
      (cliffPPRelease_value_gen (F + 2) c1 _ (wv / 2)
        (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
    refine evalF_add_nat geDefs (F + 4) c1 _ _
      (2 * Wv + (wv / 2 + 1)) ((wv - wv / 2) + 1) ?_
      (cliffPP_value_gen (F + 3) c1 _ (wv - wv / 2) (halfHi_value (F + 2) c1 _ wv (lw (F + 2))))
    exact evalF_add_nat geDefs (F + 4) c1 _ _ (2 * Wv) (wv / 2 + 1)
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 Wv (evalF_lit_any geDefs (F + 4) c1 2) (lW (F + 4)))
      (cliffPP_value_gen (F + 3) c1 _ (wv / 2) (halfLo_value (F + 2) c1 _ wv (lw (F + 2))))
  · exact evalF_mul_nat geDefs (F + 4) c1 _ _ 3 (czUnlookN (wv / 2) (wv - wv / 2))
      (evalF_lit_any geDefs (F + 4) c1 3) (czUnlookup_value F c1 _ _ _ wv lw)

/-! ### §19c THE TWO NEW CIRCUITS — `powerProductRelease` and `ge2021UnlookPhaseup`

NEITHER HAS A `spec` BLOCK.  They are internal to `ge2021Unlookup`; there is no column here and
none is claimed.  `CZ a b` IS `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:484`) and a
`.ctrl` costs its body at one more control, so the frozen price is `crzCost 0 = { cliff := 3 }` —
the same leaf §13 spends. -/

/-- the `2^(k−1−i)` half-stride, as the artifact spells it. -/
abbrev pprStride (K I : GExpr) : GExpr := .pow (.lit 2) (.sub (.sub K (.lit 1)) I)

/-- the wire the trip measures.  `.var "S"` is the INNER binder, not a parameter. -/
abbrev pprWire (P K I : GExpr) : GExpr := .add (.add P (.var "S")) (pprStride K I)

/-- the record slot, in the ℕ-monus-hostile spelling the `.prog` documents. -/
abbrev pprSlot (CB K I : GExpr) : GExpr :=
  .add (.sub (.add CB (.mul (.sub (.pow (.lit 2) I) (.lit 1)) (.pow (.lit 2) (.sub K I)))) I)
       (.sub (.var "S") (.lit 1))

abbrev pprBody (K A P CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) K
      (Circ.forRange "S" (.lit 1) (pprStride K (.var "i"))
        (Circ.seq (Circ.H (pprWire P K (.var "i")))
          (Circ.seq (Circ.measure (pprWire P K (.var "i")) (pprSlot CB K (.var "i")))
            (Circ.cif (pprSlot CB K (.var "i"))
              (Circ.seq
                (Circ.ctrl (.add P (.var "S"))
                  (Circ.Rz (.sub (.sub (.add A K) (.lit 1)) (.var "i")) (.lit 0)))
                (Circ.X (pprWire P K (.var "i")))))))))
    (Circ.seq
      (Circ.forRange "i" (.lit 0) K
        (Circ.CX (.add A (.var "i")) (.add P (.pow (.lit 2) (.var "i")))))
      (Circ.X P))

theorem powerProductRelease_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "powerProductRelease" = some d
      ∧ d.params = ["k", "addrBase", "ppBase", "cb"]
      ∧ d.body = pprBody (.var "k") (.var "addrBase") (.var "ppBase") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- `Σ_{i<m} (2^i − 1) = 2^m − m − 1` — the reflected companion of §12's `sum_two_pow_sub_one`. -/
theorem sum_two_pow_sub_one' (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ j - 1) = 2 ^ m - m - 1 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt Nat.lt_two_pow_self
      rw [Finset.sum_range_succ, ih, show (2 : Nat) ^ (p + 1) = 2 * 2 ^ p by ring]
      omega

/-- …and the CIRCUIT indexes its inner bound by `k − 1 − i`, so the reconciliation is
`Finset.sum_range_reflect` and nothing else. -/
theorem sum_two_pow_rev_sub_one (kv : Nat) :
    ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) kv]
  exact sum_two_pow_sub_one' kv

def ppReleaseCost (kv : Nat) : Cost :=
  { cliff := 5 * (2 ^ kv - kv - 1) + kv + 1, meas := 2 ^ kv - kv - 1 }

set_option maxHeartbeats 1000000 in
/-- **`powerProductRelease` PRICES TO `cliffPPRelease` / `measPPRelease`.**  No hypothesis on
`kv`: at `kv = 0` both loops are empty and the circuit is the single `X`, which is exactly
`5·(2^0 − 0 − 1) + 0 + 1 = 1`.  (Contrast `powerProduct`, which genuinely needs `1 ≤ k`.) -/
theorem powerProductRelease_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (kE aE pE cE : GExpr) (m : MapExpr) (hm : m.isId = true) (kv : Nat)
    (hkE : kE.eval eenv aenv = kv) :
    (elabAt geGadgets aenv (f + 10) eenv
        (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv
      = some (ppReleaseCost kv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := powerProductRelease_defines
  have hsub : d.body.substE (d.params.zip
      ([kE, aE, pE, cE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = pprBody (.lit (kE.eval eenv aenv)) (.lit (aE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (cE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 9 + 1) eenv
    (Circ.call "powerProductRelease" [kE, aE, pE, cE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 9) eenv hfind [kE, aE, pE, cE] hm,
      hsub, hkE, show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hn : (GExpr.lit kv).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = kv := by
    simp [nexpr_eval]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (x := ({ cliff := 5 * (2 ^ kv - kv - 1), meas := 2 ^ kv - kv - 1 } : Cost))
    (y := ({ cliff := kv + 1 } : Cost)) ?hA ?hB) ?_
  case hA =>
    -- the RELEASE loop: `Σ_{i<k} (2^(k−1−i) − 1)` trips of `{ cliff := 5, meas := 1 }`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun i => ({ cliff := 5 * (2 ^ (kv - 1 - i) - 1),
                   meas := 2 ^ (kv - 1 - i) - 1 } : Cost)) ?cell _) ?_
    case cell =>
      intro i
      rw [show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
      refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 5, meas := 1 } : Cost) (fun s => rfl) _) ?_
      simp only [pprStride, nexpr_eval, List.find?, Option.some_inj, Cost.mk.injEq]
      and_intros <;> simp <;> omega
    rw [hn]
    have hs : ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 :=
      sum_two_pow_rev_sub_one kv
    have hs5 : ∑ i ∈ Finset.range kv, 5 * (2 ^ (kv - 1 - i) - 1) = 5 * (2 ^ kv - kv - 1) := by
      rw [← Finset.mul_sum, hs]
    simp only [Option.some_inj, Cost.mk.injEq]
    refine ⟨by simp, by simp, hs5, by simp, hs⟩
  case hB =>
    -- the UNCOMPUTE cascade and the seed `X`
    rw [show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (x := ({ cliff := kv } : Cost)) (y := ({ cliff := 1 } : Cost)) ?_ rfl) ?_
    · refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_const lenv aenv 0
        ({ cliff := 1 } : Cost) (fun i => rfl) _) ?_
      rw [hn]
      simp only [Option.some_inj, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
    · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
  · simp only [Option.some_inj, ppReleaseCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq,
      Cost.mk.injEq]
    all_goals (and_intros <;> first | trivial | omega)

/-- the measured position wire — `posBase + segStride·(i//segLen) + posStride·(i%segLen)`. -/
abbrev phPos (PB SS SL PS : GExpr) : GExpr :=
  .add (.add PB (.mul SS (.div (.var "i") SL))) (.mul PS (.mod (.var "i") SL))

abbrev phBody (W PB PS SL SS KL KH PL PH TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.forRange "i" (.lit 0) W
      (Circ.seq (Circ.H (phPos PB SS SL PS))
        (Circ.seq (Circ.measure (phPos PB SS SL PS) (.add CB (.var "i")))
          (Circ.cif (.add CB (.var "i")) (Circ.X (phPos PB SS SL PS))))))
    (Circ.call "maskedPhaseParity" [W, KL, KH, PL, PH, TO, CB] (MapExpr.gen (.var "#i")))

theorem ge2021UnlookPhaseup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021UnlookPhaseup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = phBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def phaseupCost (Wv kL kH : Nat) : Cost :=
  { cliff := 2 * Wv + 3 * czUnlookN kL kH, meas := Wv }

set_option maxHeartbeats 1000000 in
/-- the release loop (`H`, the measurement, the conditional `X`: two Clifford gates and one
measurement per trip) and the one `maskedPhaseParity` call (§13) -/
theorem ge2021UnlookPhaseup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE kLE kHE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv kL kH : Nat)
    (hW : WE.eval eenv aenv = Wv) (hkL : kLE.eval eenv aenv = kL)
    (hkH : kHE.eval eenv aenv = kH) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (phaseupCost Wv kL kH) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021UnlookPhaseup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = phBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
          (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv)) (.lit (kLE.eval eenv aenv))
          (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv)) (.lit (phE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  rw [show f + 12 = f + 11 + 1 from rfl,
    FormalRV.QParam.elab_call_idM geGadgets aenv (f + 11) eenv hfind
      [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] hm, hsub, phBody,
    show f + 11 = f + 10 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (x := ({ cliff := 2 * Wv, meas := Wv } : Cost)) ?_
    (maskedPhaseParity_elab_cost (aenv := aenv) eenv lenv (f + 4) _ _ _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl kL kH hkL hkH)) ?_
  · rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_forRange]
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_unrollAsc_sum lenv aenv 0
      (fun _ => ({ cliff := 2, meas := 1 } : Cost)) (fun i => ?_) _) ?_
    · rw [show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_cif]
      rfl
    · have hn : (GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
          - (GExpr.lit 0).eval eenv aenv = Wv := by simp [nexpr_eval, hW]
      rw [hn]
      simp only [Option.some_inj, Cost.mk.injEq]
      refine ⟨by simp, by simp, ?_, by simp, ?_⟩ <;> simp [mul_comm]
  · simp only [Option.some_inj, phaseupCost, maskedPhaseParityCost, czUnlookN,
      FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
    all_goals (and_intros <;> first | trivial | ring)

/-! ### §19d THE COMPOSITION — five calls, right-nested -/

abbrev unlookBody (W PB PS SL SS WW AB PL PH TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "powerProduct" [.div WW (.lit 2), AB, PL] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "powerProduct"
        [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.call "ge2021UnlookPhaseup"
          [W, PB, PS, SL, SS, .div WW (.lit 2), .sub WW (.div WW (.lit 2)), PL, PH, TO, CB]
          (MapExpr.gen (.var "#i")))
        (Circ.seq
          (Circ.call "powerProductRelease"
            [.div WW (.lit 2), AB, PL, .add CB W] (MapExpr.gen (.var "#i")))
          (Circ.call "powerProductRelease"
            [.sub WW (.div WW (.lit 2)), .add AB (.div WW (.lit 2)), PH,
             .add (.add CB W)
               (.sub (.sub (.pow (.lit 2) (.div WW (.lit 2))) (.div WW (.lit 2))) (.lit 1))]
            (MapExpr.gen (.var "#i"))))))

theorem ge2021Unlookup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021Unlookup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = unlookBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def unlookCost (Wv wv : Nat) : Cost :=
  { t := 7 * toffPhaseupN wv, toff := toffPhaseupN wv,
    cliff := cliffUnlookN Wv wv, meas := measUnlookN Wv wv }

set_option maxHeartbeats 1000000 in
/-- **THE FIVE-WAY `.seq`, PRICED.**  `hw2 : 2 ≤ wv` is the CIRCUIT half's hypothesis
only — see §19's header. -/
theorem ge2021Unlookup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (Wv wv : Nat) (hW : WE.eval eenv aenv = Wv) (hw : wE.eval eenv aenv = wv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 16) eenv
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (unlookCost Wv wv) := by
  subst hW; subst hw
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021Unlookup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = unlookBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv))
          (.lit (psE.eval eenv aenv)) (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
          (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 15 + 1) eenv
    (Circ.call "ge2021Unlookup"
      [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 15) eenv hfind
        [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] hm, hsub,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 13 = f + 12 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 12 = f + 11 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (powerProduct_elab_cost eenv lenv (f + 7) _ _ _ (MapExpr.gen (.var "#i")) rfl
      (wE.eval eenv aenv / 2) rfl (by omega))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (powerProduct_elab_cost eenv lenv (f + 6) _ _ _ (MapExpr.gen (.var "#i")) rfl
        (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl (by omega))
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (ge2021UnlookPhaseup_elab_cost eenv lenv f _ _ _ _ _ _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl
          (WE.eval eenv aenv) (wE.eval eenv aenv / 2)
          (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl rfl rfl)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (wE.eval eenv aenv / 2) rfl)
          (powerProductRelease_elab_cost eenv lenv (f + 1) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl
            (wE.eval eenv aenv - wE.eval eenv aenv / 2) rfl))))) ?_
  simp only [Option.some_inj, unlookCost, toffPhaseupN, cliffUnlookN, measUnlookN,
    powerProductCost, ppReleaseCost, phaseupCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

/-! ### §19e THE PARSE PIN AND THE COLUMN -/

theorem ge2021Unlookup_resource_is_the_parse :
    geUnlookReq.resource =
      [ (ResKey.toffoli, .app "toffPhaseup" [.var "w"])
      , (ResKey.t, .mul (.lit 7) (.app "toffPhaseup" [.var "w"]))
      , (ResKey.clifford, .app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measUnlookup" [.var "W", .var "w"]) ] := rfl

/-- **`ge2021Unlookup`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are `specCostOK`
keys, so nothing here reads as `True`.  NO hypothesis on `wv` — the SPEC half is true at every
width, including the `wv = 1` the circuit half cannot price. -/
theorem ge2021Unlookup_R_count_parsed (dim Wv wv tOffv : Nat) :
    specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv)
      (unlookCost Wv wv) := by
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_W dim Wv wv tOffv
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_w dim Wv wv tOffv
  have htoff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "toffPhaseup" [.var "w"]) = ((toffPhaseupN wv : ℕ) : ℂ) :=
    toffPhaseup_value 61 _ _ wv lw
  have hcliff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      = ((cliffUnlookN Wv wv : ℕ) : ℂ) :=
    cliffUnlookup_value 59 _ _ _ _ Wv wv lW lw
  have hmeas : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv)
      (SExpr.app "measUnlookup" [.var "W", .var "w"]) = ((measUnlookN Wv wv : ℕ) : ℂ) :=
    measUnlookup_value 61 _ _ _ Wv wv lW lw
  intro key val hmem
  rw [ge2021Unlookup_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffPhaseupN wv) htoff
  · refine toI_of_natCast_eq (m := 7 * toffPhaseupN wv) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffPhaseupN wv : ℕ) : ℂ)
    push_cast; ring
  · exact toI_of_natCast_eq (m := cliffUnlookN Wv wv) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measUnlookN Wv wv) hmeas

/-- **THE COLUMN, WELDED.** -/
theorem ge2021Unlookup_R_count_parsed_holds (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hW : WE.eval env [("Tbar", tb)] = Wv) (hw : wE.eval env [("Tbar", tb)] = wv) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 16) env
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m))
      geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv) :=
  Meaning.SpecCost.intro
    (ge2021Unlookup_elab_cost env env off WE pbE psE slE ssE wE abE plE phE toE cbE m hm
      Wv wv hW hw hw2)
    (ge2021Unlookup_R_count_parsed dim Wv wv tOffv)

/-! ### §19f Concrete resource examples

These examples check circuit costs and the parsed resource column. They do not prove the
semantic precondition or quantum contract. The first uses w = 2, W = 3, position wires
20--22, address wires 0--1, PP bands 2--5, and cb = 0; record separation needed by the
coherent semantic path is not supplied. The computed nonzero costs remain useful regression
evidence for the resource evaluator. -/

theorem ge2021Unlookup_circuit_costs_twentysix_clifford :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = some { cliff := 26, meas := 3 } := rfl

/-- THE SECOND WIDTH — `w = 4, W = 5, tOff = 1`, where the Toffoli and `t` keys are NONZERO too
(`halfLo 4 = halfHi 4 = 2`, `toffPP 2 = 1`). -/
theorem ge2021Unlookup_circuit_costs_two_toffoli_at_width_four :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 60 []
        (Circ.call "ge2021Unlookup"
          [.lit 5, .lit 40, .lit 1, .lit 5, .lit 5, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1,
           .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 80, meas := 7 } := rfl

theorem ge2021Unlookup_column_is_satisfiable :
    SpecCost [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] (0 + 16) []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      geUnlookReq geDefs 64 (geCtxU 64 3 2 0) :=
  ge2021Unlookup_R_count_parsed_holds 64 3 2 0 (fun j => (7 * j + 3) % 8) (by omega) [] 0
    (.lit 3) (.lit 20) (.lit 1) (.lit 3) (.lit 3) (.lit 2) (.lit 0) (.lit 2) (.lit 4) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl

/-! ### §19g THE NEGATIVE CONTROLS -/

/-- **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES** — which is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem ge2021Unlookup_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = none := rfl

/-- …and a cost that gets the `meas` key wrong by the two `powerProductRelease` bands is refuted
too.  `measUnlookup` is `W + measPPRelease(halfLo) + measPPRelease(halfHi)`, and the second and
third summands are exactly what the `.prog`'s own §RECORD note says had to be added to every
stride. -/
theorem ge2021Unlookup_refutes_a_release_blind_meas (dim Wv wv tOffv : Nat)
    (hnz : (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv)
        { unlookCost Wv wv with meas := Wv } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv
  have hmem : (ResKey.meas, (SExpr.app "measUnlookup" [.var "W", .var "w"]))
      ∈ geUnlookReq.resource := by
    rw [ge2021Unlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [unlookCost, measUnlookN] at h2
  omega

-- §19 — the root of the remaining chain (2026-08-25)
#print axioms halfLo_value
#print axioms halfHi_value
#print axioms toffPP_value_gen
#print axioms cliffPP_value_gen
#print axioms cliffPPRelease_value_gen
#print axioms measPPRelease_value_gen
#print axioms czUnlookup_value
#print axioms cliffUnlookup_value
#print axioms measUnlookup_value
#print axioms toffPhaseup_value
#print axioms powerProductRelease_defines
#print axioms powerProductRelease_elab_cost
#print axioms ge2021UnlookPhaseup_defines
#print axioms ge2021UnlookPhaseup_elab_cost
#print axioms ge2021Unlookup_defines
#print axioms ge2021Unlookup_elab_cost
#print axioms ge2021Unlookup_resource_is_the_parse
#print axioms ge2021Unlookup_R_count_parsed
#print axioms ge2021Unlookup_R_count_parsed_holds
#print axioms ge2021Unlookup_column_is_satisfiable
#print axioms ge2021Unlookup_circuit_costs_twentysix_clifford
#print axioms ge2021Unlookup_circuit_costs_two_toffoli_at_width_four
#print axioms ge2021Unlookup_unelaborated_call_refuses_to_price
#print axioms ge2021Unlookup_refutes_a_release_blind_meas

/-! ## §20 `gLaRunwayAt` — **THE LOOKUP-ADDITION, AND THE FIRST COLUMN OVER *TWO* TABLES**

Three-way `.seq` of calls, and after §19 all three sub-columns are proved: `unaryQROMSegCoh` ✅ §15,
`gRunwayAdd` ✅ §11, `ge2021Unlookup` ✅ §19.

## THE CONTEXT CARRIES `T` **AND** `Tbar` — TWO TABLES, READ BY TWO DIFFERENT SUB-UNITS

`cliffQROM` reads `T` (the lookup table) and `cliffUnlookup` reads `Tbar` (the unlookup mask).  A
context carrying only one of them silently reads the other as the constant `0` — the
`arrRowPop_is_not_table_blind` defect, now with two ways to happen.  `geCtxL` carries both, the
circuit's `ArrEnv` carries both, and `gLaRunwayAt_refutes_a_qrom_table_blind_cost` /
`_refutes_an_unlookup_table_blind_cost` are the two checks that each `Σ` is load-bearing
SEPARATELY.

## THE TRANSCRIPTION COST AGAIN — §15's THREE VALUE LEMMAS ARE PINNED TO `geCtxQ`

`toffQROM_value` / `measQROM_value` / `cliffQROM_value` are stated at `geCtxQ`, a four-name context
whose only array is `T`, and `gLaRunwayAt`'s line reaches `cliffQROM` at the ARGUMENTS
`(w, W, 0, tOff)` — a literal `0` for `base`, and in a context that also carries `Tbar`.  §20a
re-derives all three `Ctx`-GENERALLY, exactly as §19b did for §12's and §13's.  Likewise §11's
`runwayAdd_value` (pinned to `geCtxR`).

## ONE NONLINEAR STEP, AND IT IS WHY `runwayAddCost` IS SPELLED THE WAY IT IS

The `t` key needs `pc·(14·pl) = 7·(pc·(2·pl))`, which is NONLINEAR in `pc` and `pl` and which
`omega` refuses.  §11's docstring already explains that `runwayAddCost` is spelled `pc * (14 * pl)`
so that ITS last step is structural; here the identity is handed to `omega` as a `ring`-proved
hypothesis, so `omega` sees two atoms related by a factor of 7 and stays linear.

## THE FUEL IS `f + 6·w + 20`, and the sub-calls sit at `f + 4` (QROM, whose own `+6·d+14` is
the composition slack §15 was stated for), `f + 6·w + 6` (`gRunwayAdd`) and `f + 6·w + 1` (§19).
That clears the ladder's measured floor of `6·w + 6` with margin 14.

## `2 ≤ w` IS INHERITED FROM §19's CIRCUIT HALF, NOT ADDED HERE

`gLaRunwayAt`'s own `requires` says `0 < w`; `ge2021Unlookup_elab_cost` needs `2 ≤ w` because
`powerProduct` does.  The SPEC half (`gLaRunwayAt_R_count_parsed`) carries no width hypothesis. -/

/-! ### §20a THE `Ctx`-GENERAL VALUE LEMMAS §15 AND §11 COULD NOT SUPPLY -/

/-- …and at a SIX-parameter `define`.  `cliffLookupAdd` is this file's first. -/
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

set_option maxHeartbeats 1000000 in
/-- **§15's `cliffQROM_value`, AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENTS.**  The `base`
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

set_option maxHeartbeats 1000000 in
/-- **§11's `runwayAdd_value`, `Ctx`-GENERAL.**  Same "one proof, two keys" parametricity in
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

/-! ### §20b THE THREE `lookupAdd` `define`s -/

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

def toffLookupAddN (wv b g p : Nat) : Nat :=
  (2 ^ wv - 1) + ((b + g - 1) / g) * (2 * p) + toffPhaseupN wv

def cliffLookupAddN (wv Wv b g p tOffv : Nat) (tT : Nat → Nat) : Nat :=
  (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p)
    + cliffUnlookN Wv wv

def measLookupAddN (wv Wv : Nat) : Nat := (2 ^ wv - 1) + measUnlookN Wv wv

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

set_option maxHeartbeats 1000000 in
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

/-! ### §20c THE CIRCUIT — three calls, right-nested -/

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

set_option maxHeartbeats 1000000 in
/-- **THE THREE-WAY `.seq`, PRICED.**  `hw2 : 2 ≤ wv` is inherited from §19's circuit
half; the SPEC half below carries no width hypothesis. -/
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
  -- THE ONE NONLINEAR IDENTITY, handed to `omega` as an atom relation rather than left to it.
  have hmul : (bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
        * (14 * pE.eval eenv aenv)
      = 7 * ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
              * (2 * pE.eval eenv aenv)) := by ring
  simp only [Option.some_inj, laRunwayCost, toffLookupAddN, cliffLookupAddN, measLookupAddN,
    qromCost, runwayAddCost, unlookCost, toffPhaseupN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

/-! ### §20d THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- SIX names AND **TWO** tables.  `ctxOf` alone would read both `Σ`s as `0`. -/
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

set_option maxHeartbeats 1000000 in
/-- **`gLaRunwayAt`'s `resource` COLUMN HOLDS.**  All five declared keys are `specCostOK` keys.
`hbg : 1 ≤ bits + gSep` is `ceilDiv`'s ℕ-subtraction precondition, and the block's own
`requires 0 < gSep` is strictly stronger — it is CARRIED, not added. -/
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

/-- **THE COLUMN, WELDED.** -/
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
tables also do not establish the constructive phase-table contract. The theorem below is a
valid nonzero resource-column example, not a witness of the full source precondition.
Its multi-piece resource coverage is intentionally preserved. -/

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

/-! ### §20f THE NEGATIVE CONTROLS — **ONE PER TABLE** -/

theorem gLaRunwayAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 4, .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- **A `T`-BLIND `clifford` IS REFUTED** — the `cliffQROM` half of the key. -/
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

-- §20 — the lookup addition, over TWO tables (2026-08-25)
#print axioms evalF_app6_unfold
#print axioms toffQROM_value_gen
#print axioms measQROM_value_gen
#print axioms cliffQROM_value_gen
#print axioms runwayAdd_value_gen
#print axioms toffLookupAdd_value
#print axioms cliffLookupAdd_value
#print axioms measLookupAdd_value
#print axioms gLaRunwayAt_defines
#print axioms gLaRunwayAt_elab_cost
#print axioms gLaRunwayAt_resource_is_the_parse
#print axioms gLaRunwayAt_R_count_parsed
#print axioms gLaRunwayAt_R_count_parsed_holds
#print axioms gLaRunwayAt_circuit_costs_eleven_toffoli
#print axioms gLaRunwayAt_column_is_satisfiable
#print axioms gLaRunwayAt_unelaborated_call_refuses_to_price
#print axioms gLaRunwayAt_refutes_a_qrom_table_blind_cost

/-! ## §21 `gLaRwAtLoaded` — **PURE COMPOSITION, AND THE `2·wExp + 2·wMul` IS THE FOUR COPIES**

Five-way `.seq`: `copyWindowTo` ✅ ×2, `gLaRunwayAt` (§20), `copyWindowTo` ✅ ×2.  The
`2·wExp + 2·wMul` in the `clifford` line is EXACTLY those four calls (`wExp + wMul + wMul + wExp`)
— it is not a fudge term, and the census reading that made it visible was `cliff = 77` here against
`gLaRunwayAt`'s `73`, difference `4 = 2·1 + 2·1`.

THE SPEC HALF NEEDS NO NEW VALUE LEMMA.  §20b's three are stated at an ARBITRARY argument
`SExpr`, so they apply at `wExp + wMul` unchanged — which is the whole point of having written them
`Ctx`-generally rather than pinned.

FUEL `f + 6·(wExp+wMul) + 24`: the four copies at `f + 6w + 19`, `f + 6w + 18`, `f + 6w + 16`,
`f + 6w + 16` and `gLaRunwayAt` at `f`.  Measured floor `6·w + 10`; margin 14. -/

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

#print axioms gLaRwAtLoaded_circuit_costs_eleven_toffoli
#print axioms gLaRwAtLoaded_unelaborated_call_refuses_to_price

/-! ## §22 `gMultiplyAddRwLoaded` — **THE Σ-FOLD: A LOOP WHOSE CELL IS A CALL WITH A MOVING
    ARGUMENT**

Body is `for 0 ≤ k < numWinMul: gLaRwAtLoaded(…, tOff := ((2·m + pass)·numWinMul + k)·tSize, …)`.
The `clifford` line is literally a `.sum`, so the two halves meet as **`Grover.cost_call_forRange_sum`
on the circuit and `evalF_sum_nat` on the spec** — the SAME shape as §19's `czUnlookup`, and the
third and last application of the one technique §10′ named.

THE OTHER FOUR KEYS ARE CONSTANT CELLS and fold by `Finset.sum_const`.  `costN?_env_congr` is
NOT on this path: `gLaRwAtLoaded_elab_cost` is already stated at an arbitrary `eenv`, so the loop's
cell environment is just another instance.

**THE `t` KEY IS NONLINEAR AGAIN.**  The circuit folds to `numWinMul · (7 · X)` and the artifact
writes `(7 · numWinMul) · X`; `omega` refuses that, so the identity is `ring`-proved and rewritten
at the ℕ level inside the cast rather than left to the arithmetic tactic.

**MEASURED INSIDE THE `requires`, AND THE FIRST POINT WAS OUTSIDE IT.**  This block requires
`numWinMul = ceilDiv(pieceCount(bits,gSep)·pieceLen, wMul)`, which at `bits=4, gSep=2, pieceLen=2,
wMul=1` is `ceilDiv(4,1) = 4` — the probe's first reading used `numWinMul = 1` and was therefore a
confident number about a point the block excludes.  ℕ-monus clamps silently; the witness below is
the repaired one. -/

/-- the per-trip record stride, spelled INLINE as a `.prog` body must (§9.3): it is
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

/-! ### §22a Concrete loaded-pass resource example

This example has four lookup windows, wExp = wMul = 1, W = 3, bits = 4,
gSep = pieceLen = 2, data bases 0/10, output base 16, zone base 20, exponent base 52, ctrl = 53,
and cb = 0. Its ceilDiv window count and computed costs are valid. It violates
ctrl < cb, so it is not a full source precondition witness. The existing theorem
continues to verify the parsed resource column at this general multi-piece point. -/

theorem gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 52, .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = none := rfl

#print axioms gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price

/-! ## §23 `gModExpIdealLoaded` — **THE MODULAR-EXPONENTIATION CHAIN, AND THE FIRST
    THREE-LEVEL `Σ` IN THIS LANE**

PRE-FLIGHT FIRST (owner's standing instruction).  `scripts/lean_checks/ProbeSpecPreflight.lean
FormalRV/Audit/GidneyEkera2021/GE2021.prog --only gModExpIdealLoaded --points 400` reports
**AGREES** — six admissible points (0 discarded for failing `requires`), all five constrained keys
equal at each, widths `wExp ∈ {1,…,6}`.  Only then was anything proved.

## THE SHAPE

`for 0 ≤ m < numMults: gMultiplicationRwLoaded(…, cb + m·(2·numWinMul·stride))`, and
`gMultiplicationRwLoaded` is a two-call `.seq` of §22 at `pass = 0` and `pass = 1`.  So the circuit
half is **`cost_call_forRange_sum` over `Grover.cost_seq` of two §22 instances** — no new induction,
no new loop rule.

`gMultiplicationRwLoaded` now has a source `spec` block. It is a two-pass intermediate,
and the resource proof below gives a pricing lemma and a
`*_defines` pin but no column — and that is why §23's fuel has to account for its `.seq` level
explicitly rather than inheriting a proved one.

## THE FUEL, AND HOW ITS FLOOR WAS ESTABLISHED

`f + 6·(wExp+wMul) + 28` for `gMultiplicationRwLoaded` — §22's `+26`, plus ONE `elab_call_idM` peel
(`+1`) and ONE `elab_seq` level (`+1`) — and `f + 6·(wExp+wMul) + 30` for `gModExpIdealLoaded`,
which is that plus `cost_call_forRange_sum`'s `+2`.  **NOT fitted by raising a numeral until the
answer stopped moving** (rule 2: trustworthy fuel is not an up-set): every summand is the arity of a
rule that is applied by name in the proof below, and the whole thing is a FUNCTION of the width, as
`unaryQROMSegCoh`'s `off + 6·d + 14` is.  The handoff predicted `+29`; it is `+30`, because the
`gMultiplicationRwLoaded` CALL PEEL is a level of its own on top of the `seq`.

## WHICH KEYS

`toffoli t clifford rot meas` — the five `specCostOK` constrains.  **Not** `depth`, `width`, `ops`,
`qubits`; this block declares only the five. -/

/-! ### §23a THE TWO MISSING `.app` ARITIES — SEVEN AND NINE -/

/-- `toffLaChain` is this file's first SEVEN-parameter `define`. -/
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

/-- …and `cliffLaChain` is its first NINE-parameter one. -/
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

/-- The `Finset` form of `evalF_sum_nat` — §22 spelled this inline three times. -/
theorem geSumF (f : Nat) (c : Ctx) (v : String) (bd bo : SExpr) (n : Nat) (g : Nat → Nat)
    (hn : toN (SExpr.evalF geDefs f c bd) = n)
    (hpt : ∀ j, j < n → SExpr.evalF geDefs f (c.withVar v ((j : ℕ) : ℂ)) bo = ((g j : ℕ) : ℂ)) :
    SExpr.evalF geDefs f c (.sum v bd bo) = ((∑ j ∈ Finset.range n, g j : ℕ) : ℂ) := by
  rw [evalF_sum_nat geDefs f c v bd bo n g hn hpt, list_map_sum_range]

/-- A `Σ` BINDER DOES NOT DISTURB A NAME IT DOES NOT SHADOW — stated at an ARBITRARY fuel so it
    can be spent under the next binder down (the structural lesson §19b/§20a paid for). -/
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

/-- `withVar` touches `vars` ONLY, so a TABLE binding survives every `Σ` binder — `rfl`, and
    that is why the two tables are carried as one hypothesis on the outermost context. -/
theorem geArrUnder (c : Ctx) (v nm : String) (w : ℂ) (t : Nat → Nat)
    (h : ∀ j, c.lookupArr nm j = ((t j : ℕ) : ℂ)) :
    ∀ j, (c.withVar v w).lookupArr nm j = ((t j : ℕ) : ℂ) := h

/-! ### §23b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

TWO of them, and the inner one is the load-bearing one: a pin on `gModExpIdealLoaded`'s call
cannot witness `gMultiplicationRwLoaded`'s body (the `*_lookup`/callee-pin trap). -/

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

/-- `m` is the LOOP BINDER here, not a parameter, so it survives `substE` as a `.var`.  It is
    passed TWICE — once as `eWin` and once as `m` — which is why the two `.var "m"`s below are not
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

/-! ### §23c THE COST WITNESSES — SPELLED TO MATCH THE THREE `laChain` `define`s -/

def toffLaChainN (weV wmV b g p nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (weV + wmV) b g p

def measLaChainN (weV wmV Wv nm nwm : Nat) : Nat :=
  2 * nm * nwm * measLookupAddN (weV + wmV) Wv

/-- the THREE-level `Σ` `cliffLaChain` writes, verbatim. -/
def modExpCliffN (weV wmV Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * m + pp) * nwm + k) * tsz) tT)

/-- the two passes of ONE multiplication — §22 at `pass = 0` and `pass = 1`. -/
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

/-- THE BRIDGE: the artifact's `Σ p < 2` IS the circuit's two passes.  `Finset.sum_range_succ`
    twice; stated as an EQUATION so the negative control below can be refuted by `omega`. -/
theorem modExpCliffN_as_two_passes (weV wmV Wv b g p nm nwm tsz : Nat) (tT : Nat → Nat) :
    modExpCliffN weV wmV Wv b g p nm nwm tsz tT
      = ∑ m ∈ Finset.range nm, mulRwCliffN weV wmV Wv b g p m nwm tsz tT := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [mulRwCliffN, mulAddCliffN, Finset.sum_range_succ]

/-! ### §23d THE PRICING LEMMAS — the `.seq` of two §22s, then the loop over it -/

/-! ### §23e THE SPEC HALF — three `define`s, and the three-level `Σ` -/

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

/-! ### §23f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- NINE names AND **TWO** tables.  `ctxOf` alone would read the whole `cliffLaChain` `Σ` as
`0` — the `specFreeName` vacuity that has cost this tree a column before. -/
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

/-! ### §23g Concrete modular-exponentiation resource example

At one multiplication and four windows, the resource calculation is exactly two passes:
t = 616, toff = 88, cliff = 616, and meas = 48. The historical parameters use
bits = 4, gSep = pieceLen = 2, ctrl = 54, and cb = 0; in particular they violate
the current ctrl < cb requirement. These are nonzero resource-column witnesses, not
semantic precondition certificates or correctness proofs for modular exponentiation. -/

/-! ### §23h THE NEGATIVE CONTROLS -/

theorem gModExpIdealLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 16, .lit 20,
           .lit 52, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = none := rfl

/-- …and the TABLE is load-bearing on this column too: the two `Σ`s over `T`/`Tbar` are inside
`cliffLookupAdd`, so a different table is a different Clifford count. -/
theorem gModExpIdealLoaded_sees_the_table :
    modExpCliffN 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) = 568
      ∧ modExpCliffN 1 1 3 4 2 2 1 4 8 (fun _ => 0) = 536 := ⟨by decide, by decide⟩

-- §23 — the modular-exponentiation chain (2026-08-25)
#print axioms evalF_app7_unfold
#print axioms evalF_app9_unfold
#print axioms gMultiplicationRwLoaded_defines
#print axioms gModExpIdealLoaded_defines
#print axioms measLaChain_value
#print axioms gModExpIdealLoaded_resource_is_the_parse
#print axioms gModExpIdealLoaded_unelaborated_call_refuses_to_price
#print axioms gModExpIdealLoaded_sees_the_table

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
