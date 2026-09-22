/-
  FormalRV.Audit.GidneyEkera2021.Resource.Chain — §19-§23: **THE COMPOSITION CHAIN, ROOT TO
  MODULAR EXPONENTIATION.**

  * §19 `ge2021Unlookup` — the root of the remaining chain; five calls, right-nested.
  * §20 `gLaRunwayAt` — the lookup-addition, the first column over TWO tables.
  * §21 `gLaRwAtLoaded` — pure composition.
  * §22 `gMultiplyAddRwLoaded` — the Σ-fold: a loop whose cell is a call with a moving argument.
  * §23 `gModExpIdealLoaded` — the modular-exponentiation chain.

  The `Ctx`-general value lemmas each level needs are stated where they are first needed (§19b,
  §20a) rather than hoisted, because each is proved by the `evalF` unfolding of ITS OWN `define`
  and reads nothing else.

  Split out of `GidneyEkera2021/ResourceProof.lean` on 2026-08-26; content byte-identical.
-/
import FormalRV.Audit.GidneyEkera2021.Resource.Loops
open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.ResourceProof

-- ⚠ `Binding` carries `ctxOf`; without it `geCtx` below elaborates to an `autoImplicit` and the
--   whole file type-checks about nothing.  That is why `autoImplicit` is OFF above.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)

/-! ## §19 ★★★★★★ `ge2021Unlookup` — **THE ROOT OF THE REMAINING CHAIN**

§10′ names this the only open LEAF: `gLaRunwayAt` → `gLaRwAtLoaded` → `gMultiplyAddRwLoaded` →
`gModExpIdealLoaded` → `ge2021Ideal` are all downstream of it.  Nothing here is blocked on a rule.

## ★★ WHAT IS NEW, AND WHAT IS NOT

Two gadgets are priced for the first time — `powerProductRelease` and `ge2021UnlookPhaseup` — and
**neither has a `spec` block**, because they are internal.  They are priced directly on the circuit;
there is no column to look for.  Everything else is composition: `Grover.cost_seq` ×4 over §12's
`powerProduct` (twice), the two new lemmas, and §13's `maskedPhaseFlips` under the phaseup loop.

## ★★★ THE TRANSCRIPTION COST §10′ NAMED, PAID

`toffPP_value` / `cliffPP_value` (§12) are stated at `geCtxK`, a ONE-NAME context, and
`ge2021Unlookup`'s line reaches them at the ARGUMENT `halfLo(w)` rather than at a bare `.var "k"`.
So §19b re-derives them `Ctx`-GENERALLY, with the argument an arbitrary `SExpr` carrying a value
hypothesis — the shape `cliffCtrlAdd_shape_value` and `relocAdder_coef_value` already had.  The same
generality is what lets `czMasked_value_gen` be spent UNDER `czUnlookup`'s outer `Σ` binder, which
§13's `geCtxT`-pinned `czMasked_value` cannot be.

## ⚠⚠ ONE HYPOTHESIS IS NEEDED BY ONE HALF ONLY

`powerProduct_elab_cost` carries `1 ≤ k` (§12: at `k = 0` the circuit costs `{cliff := 2}` while
`cliffPP 0 = 1`).  `ge2021Unlookup` calls it at `w//2` and at `w − w//2`, so its CIRCUIT half needs
`2 ≤ w`; its SPEC half needs nothing, and the block's own `requires` says only `0 < w`.  **The
`requires` is NOT narrowed to match** — that would make it unsatisfiable at `w = 1` while proving
nothing.  `ge2021Unlookup_elab_cost` carries `hw2` and `ge2021Unlookup_R_count_parsed` does not.

## ⚠ THE FUEL, COMPUTED FROM THE PARSED BODIES (not guessed, and not "raised until stable")

  * `powerProductRelease_elab_cost` at `f + 10` — `call`, `seq`, two `forRange`s, `seq`, `seq`,
    `cif`, `seq`, `ctrl`, `Rz`;
  * `ge2021UnlookPhaseup_elab_cost` at `f + 12` — `maskedPhaseFlips` at `f + 6`, then
    `seq`/`cif`/`seq`/`seq`, then `cost_call_forRange_sum`'s own `+2`;
  * `ge2021Unlookup_elab_cost` at `f + 16`, the five sub-calls at `f + 7`, `f + 6`, `f`, `f + 1`,
    `f + 1`.
★ `16` clears the measured floor of `14` (`GE2021FuelLadder.lean`, constant in `w`) with margin 2.
⚠ And the floor matters only for MEASURING: these lemmas PROVE the cost, so an under-fuelled
plausible-wrong-number cannot survive them.

## ⚠ THE CONTEXT CARRIES `Tbar`

`geCtxU` is not `ctxOf` alone, for §13's reason: a table-blind context reads every `Tbar[…]` as `0`,
collapses `czUnlookup` and asserts a SMALLER, FALSE `clifford`.
`ge2021Unlookup_refutes_a_table_blind_cost` is that defect made numeric. -/

/-! ### §19a THE CONTEXT — `W`, `w`, `tOff`, and the table -/

noncomputable def geCtxU (dim Wv wv tOffv : Nat) (tb : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("W", Wv), ("w", wv), ("tOff", tOffv)] with
    arrs := [("Tbar", fun j => ((tb j : ℕ) : ℂ))] }

theorem geCtxU_vars (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("W", ((Wv : ℕ) : ℂ)), ("w", ((wv : ℕ) : ℂ)),
       ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem lookU_W (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "W" = ((Wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_w (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "w" = ((wv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem lookU_tOff (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, geCtxU_vars]

theorem geCtxU_lookupTbar (dim Wv wv tOffv : Nat) (tb : Nat → Nat) (j : Nat) :
    (geCtxU dim Wv wv tOffv tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxU]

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
                body := SExpr.sum "i" (.var "W")
                          (.app "czMasked"
                            [ .app "halfLo" [.var "w"], .app "halfHi" [.var "w"]
                            , .add (.mul (.var "tOff")
                                     (.mul (.var "W")
                                       (.pow (.lit 2) (.app "halfLo" [.var "w"]))))
                                   (.mul (.var "i")
                                     (.pow (.lit 2) (.app "halfLo" [.var "w"]))) ]) }) := rfl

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
    `czUnlookup`'s offset raises `2` to an `.app`. -/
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

/-- ★ §12's `toffPP_value`, `Ctx`-GENERAL and at an arbitrary argument.  ⚠ Carries NO hypothesis on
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

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **§13's `czMasked_value`, AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s.**

⚠ THIS IS THE WHOLE REASON §19 IS NOT A MECHANICAL COPY OF §13.  `czMasked_value` is pinned to
`geCtxT` and its arguments are the three bare `.var`s, so it CANNOT be spent under `czUnlookup`'s
outer `Σ` binder, where the third argument MOVES with the trip index. -/
theorem czMasked_value_gen (F : Nat) (c : Ctx) (KL KH TO : SExpr) (kL kH tOffv : Nat)
    (tb : Nat → Nat)
    (hKL : SExpr.evalF geDefs (F + 2) c KL = ((kL : ℕ) : ℂ))
    (hKH : SExpr.evalF geDefs (F + 2) c KH = ((kH : ℕ) : ℂ))
    (hTO : SExpr.evalF geDefs (F + 2) c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 3) c (SExpr.app "czMasked" [KL, KH, TO])
      = ((czMaskedN kL kH tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czMasked" "kL" "kH" "tOff" _ czMasked_lookup (F + 2) c KL KH TO,
      hKL, hKH, hTO]
  set c1 : Ctx :=
    { c with vars := ("kL", ((kL : ℕ) : ℂ)) :: ("kH", ((kH : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have l1 : c1.lookupVar "kL" = ((kL : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l2 : c1.lookupVar "kH" = ((kH : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have l3 : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine (evalF_sum_nat geDefs (F + 2) c1 "mL" (.pow (.lit 2) (.var "kL")) _ (2 ^ kL)
      (fun mL => mpfRow tb tOffv kH mL) ?_ ?_).trans ?_
  · rw [evalF_pow_two_var geDefs (F + 2) c1 "kL" kL l1]
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    set c2 : Ctx := c1.withVar "mL" ((j : ℕ) : ℂ) with hc2
    have m2 : c2.lookupVar "kH" = ((kH : ℕ) : ℂ) := by
      have h : c2.lookupVar "kH" = c1.lookupVar "kH" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l2]
    have m3 : c2.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, l3]
    have mL2 : c2.lookupVar "mL" = ((j : ℕ) : ℂ) := by
      rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ i, c2.lookupArr "Tbar" i = ((tb i : ℕ) : ℂ) := by
      intro i; rw [hc2]; show c1.lookupArr "Tbar" i = _; exact larr i
    refine (evalF_sum_nat geDefs (F + 2) c2 "mH" (.pow (.lit 2) (.var "kH")) _ (2 ^ kH)
        (fun mH => if (tb (tOffv + j)).testBit mH then 1 else 0) ?_ ?_).trans ?_
    · rw [evalF_pow_two_var geDefs (F + 2) c2 "kH" kH m2]
      simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro i _
      set c3 : Ctx := c2.withVar "mH" ((i : ℕ) : ℂ) with hc3
      have n3 : c3.lookupVar "mH" = ((i : ℕ) : ℂ) := by
        rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
      have nT : c3.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by
        have h : c3.lookupVar "tOff" = c2.lookupVar "tOff" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, m3]
      have nL : c3.lookupVar "mL" = ((j : ℕ) : ℂ) := by
        have h : c3.lookupVar "mL" = c2.lookupVar "mL" := by
          rw [hc3]; simp [Ctx.withVar, Ctx.lookupVar]
        rw [h, mL2]
      have narr : ∀ u, c3.lookupArr "Tbar" u = ((tb u : ℕ) : ℂ) := by
        intro u; rw [hc3]; show c2.lookupArr "Tbar" u = _; exact marr u
      refine evalF_bit_call (F + 1) c3 _ _ (tb (tOffv + j)) i ?_ ?_
      · rw [evalF_idx_any]
        have hidx : SExpr.evalF geDefs (F + 1) c3 (.add (.var "tOff") (.var "mL"))
            = ((tOffv + j : ℕ) : ℂ) :=
          evalF_add_nat geDefs (F + 1) c3 _ _ tOffv j
            (by rw [evalF_var_any]; exact nT) (by rw [evalF_var_any]; exact nL)
        rw [hidx]
        simp only [toN, toI_natCast, Int.toNat_natCast]
        exact narr (tOffv + j)
      · rw [evalF_var_any]; exact n3
    · rw [list_map_sum_range]; rfl
  · rw [list_map_sum_range]; rfl

/-- the outer `Σ` of `czUnlookup`, at the ℕ level. -/
def czUnlookN (Wv kL kH tOffv : Nat) (tb : Nat → Nat) : Nat :=
  ∑ i ∈ Finset.range Wv, czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE ARRAY-Σ UNDER A BINDER.**  `evalF_sum_nat` on the outer `Σ`, `czMasked_value_gen`
as its cell — the technique §10′ says is applied three times in what remains. -/
theorem czUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv tOffv : Nat)
    (tb : Nat → Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 4) c (SExpr.app "czUnlookup" [WE, WW, TO])
      = ((czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "czUnlookup" "W" "w" "tOff" _ czUnlookup_lookup (F + 3) c WE WW TO,
      hW (F + 3), hw (F + 3), hTO (F + 3)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : c1.lookupVar "W" = ((Wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lw : c1.lookupVar "w" = ((wv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have lt : c1.lookupVar "tOff" = ((tOffv : ℕ) : ℂ) := by simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine (evalF_sum_nat geDefs (F + 3) c1 "i" (.var "W") _ Wv
      (fun i => czMaskedN (wv / 2) (wv - wv / 2)
        (tOffv * (Wv * 2 ^ (wv / 2)) + i * 2 ^ (wv / 2)) tb) ?_ ?_).trans ?_
  · rw [evalF_var_any, lW]; simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro i _
    set c2 : Ctx := c1.withVar "i" ((i : ℕ) : ℂ) with hc2
    have mW : ∀ f, SExpr.evalF geDefs f c2 (.var "W") = ((Wv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "W" = c1.lookupVar "W" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lW]
    have mw : ∀ f, SExpr.evalF geDefs f c2 (.var "w") = ((wv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "w" = c1.lookupVar "w" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lw]
    have mt : ∀ f, SExpr.evalF geDefs f c2 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any]
      have h : c2.lookupVar "tOff" = c1.lookupVar "tOff" := by
        rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      rw [h, lt]
    have mi : ∀ f, SExpr.evalF geDefs f c2 (.var "i") = ((i : ℕ) : ℂ) := by
      intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
    have marr : ∀ j, c2.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
      intro j; rw [hc2]; show c1.lookupArr "Tbar" j = _; exact larr j
    have hlo : SExpr.evalF geDefs (F + 2) c2 (.app "halfLo" [.var "w"]) = ((wv / 2 : ℕ) : ℂ) :=
      halfLo_value (F + 1) c2 _ wv (mw (F + 1))
    refine czMasked_value_gen F c2 _ _ _ (wv / 2) (wv - wv / 2)
      (tOffv * (Wv * 2 ^ (wv / 2)) + i * 2 ^ (wv / 2)) tb hlo
      (halfHi_value (F + 1) c2 _ wv (mw (F + 1))) ?_ marr
    refine evalF_add_nat geDefs (F + 2) c2 _ _
      (tOffv * (Wv * 2 ^ (wv / 2))) (i * 2 ^ (wv / 2)) ?_ ?_
    · exact evalF_mul_nat geDefs (F + 2) c2 _ _ tOffv (Wv * 2 ^ (wv / 2)) (mt (F + 2))
        (evalF_mul_nat geDefs (F + 2) c2 _ _ Wv (2 ^ (wv / 2)) (mW (F + 2))
          (evalF_pow_two_gen (F + 2) c2 _ (wv / 2) hlo))
    · exact evalF_mul_nat geDefs (F + 2) c2 _ _ i (2 ^ (wv / 2)) (mi (F + 2))
        (evalF_pow_two_gen (F + 2) c2 _ (wv / 2) hlo)
  · rw [list_map_sum_range]; rfl

/-- the `clifford` line's ℕ value, SPELLED IN THE `define`'s OWN LEFT-ASSOCIATED ORDER. -/
def cliffUnlookN (Wv wv tOffv : Nat) (tb : Nat → Nat) : Nat :=
  2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
    + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
    + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1)
    + 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb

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
theorem cliffUnlookup_value (F : Nat) (c : Ctx) (WE WW TO : SExpr) (Wv wv tOffv : Nat)
    (tb : Nat → Nat)
    (hW : ∀ f, SExpr.evalF geDefs f c WE = ((Wv : ℕ) : ℂ))
    (hw : ∀ f, SExpr.evalF geDefs f c WW = ((wv : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TO = ((tOffv : ℕ) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "cliffUnlookup" [WE, WW, TO])
      = ((cliffUnlookN Wv wv tOffv tb : ℕ) : ℂ) := by
  rw [evalF_app3_unfold "cliffUnlookup" "W" "w" "tOff" _ cliffUnlookup_lookup (F + 4) c WE WW TO,
      hW (F + 4), hw (F + 4), hTO (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("W", ((Wv : ℕ) : ℂ)) :: ("w", ((wv : ℕ) : ℂ))
                      :: ("tOff", ((tOffv : ℕ) : ℂ)) :: c.vars } with hc1
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lw : ∀ f, SExpr.evalF geDefs f c1 (.var "w") = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lt : ∀ f, SExpr.evalF geDefs f c1 (.var "tOff") = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larr : ∀ j, c1.lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harr j
  refine evalF_add_nat geDefs (F + 4) c1 _ _
    (2 * Wv + (wv / 2 + 1) + ((wv - wv / 2) + 1)
      + (5 * (2 ^ (wv / 2) - wv / 2 - 1) + wv / 2 + 1)
      + (5 * (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) + (wv - wv / 2) + 1))
    (3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb) ?_ ?_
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
  · exact evalF_mul_nat geDefs (F + 4) c1 _ _ 3
      (czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb)
      (evalF_lit_any geDefs (F + 4) c1 3)
      (czUnlookup_value F c1 _ _ _ Wv wv tOffv tb lW lw lt larr)

/-! ### §19c THE TWO NEW CIRCUITS — `powerProductRelease` and `ge2021UnlookPhaseup`

⚠ NEITHER HAS A `spec` BLOCK.  They are internal to `ge2021Unlookup`; there is no column here and
none is claimed.  ★ `CZ a b` IS `.ctrl a (.Rz b (.lit 0))` (`QParam/GateLang.lean:484`) and a
`.ctrl` costs its body at one more control, so the frozen price is `crzCost 0 = { cliff := 3 }` —
the same leaf §13 spends. -/

/-- the `2^(k−1−i)` half-stride, as the artifact spells it. -/
abbrev pprStride (K I : GExpr) : GExpr := .pow (.lit 2) (.sub (.sub K (.lit 1)) I)

/-- the wire the trip measures.  ⚠ `.var "S"` is the INNER binder, not a parameter. -/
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

/-- ★ `Σ_{i<m} (2^i − 1) = 2^m − m − 1` — the reflected companion of §12's `sum_two_pow_sub_one`. -/
theorem sum_two_pow_sub_one' (m : Nat) :
    ∑ j ∈ Finset.range m, (2 ^ j - 1) = 2 ^ m - m - 1 := by
  induction m with
  | zero => rfl
  | succ p ih =>
      have hp : p + 1 ≤ 2 ^ p := Nat.succ_le_of_lt Nat.lt_two_pow_self
      rw [Finset.sum_range_succ, ih, show (2 : Nat) ^ (p + 1) = 2 * 2 ^ p by ring]
      omega

/-- ★★ …and the CIRCUIT indexes its inner bound by `k − 1 − i`, so the reconciliation is
`Finset.sum_range_reflect` and nothing else. -/
theorem sum_two_pow_rev_sub_one (kv : Nat) :
    ∑ i ∈ Finset.range kv, (2 ^ (kv - 1 - i) - 1) = 2 ^ kv - kv - 1 := by
  rw [Finset.sum_range_reflect (fun j => 2 ^ j - 1) kv]
  exact sum_two_pow_sub_one' kv

def ppReleaseCost (kv : Nat) : Cost :=
  { cliff := 5 * (2 ^ kv - kv - 1) + kv + 1, meas := 2 ^ kv - kv - 1 }

set_option maxHeartbeats 1000000 in
/-- ★★★★ **`powerProductRelease` PRICES TO `cliffPPRelease` / `measPPRelease`.**  ⚠ No hypothesis on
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
    simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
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
      simp only [pprStride, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, List.find?, Option.some_inj, Cost.mk.injEq]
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
  Circ.forRange "i" (.lit 0) W
    (Circ.seq (Circ.H (phPos PB SS SL PS))
      (Circ.seq (Circ.measure (phPos PB SS SL PS) (.add CB (.var "i")))
        (Circ.cif (.add CB (.var "i"))
          (Circ.seq
            (Circ.call "maskedPhaseFlips"
              [KL, KH, PL, PH,
               .add (.mul TO (.mul W (.pow (.lit 2) KL))) (.mul (.var "i") (.pow (.lit 2) KL))]
              (MapExpr.gen (.var "#i")))
            (Circ.X (phPos PB SS SL PS))))))

theorem ge2021UnlookPhaseup_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "ge2021UnlookPhaseup" = some d
      ∧ d.params = ["W", "posBase", "posStride", "segLen", "segStride", "kL", "kH",
                    "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body = phBody (.var "W") (.var "posBase") (.var "posStride") (.var "segLen")
                   (.var "segStride") (.var "kL") (.var "kH") (.var "ppLow") (.var "ppHigh")
                   (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def phaseupCost (Wv kL kH tOffv : Nat) (tb : Nat → Nat) : Cost :=
  { cliff := 2 * Wv + 3 * czUnlookN Wv kL kH tOffv tb, meas := Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE VARYING CELL IS A CALL WHOSE THIRD ARGUMENT MOVES.**  §13's
`maskedPhaseFlips_elab_cost` is already stated at TWO environments and at arbitrary argument
`GExpr`s, so `cost_call_forRange_sum` instantiates it directly and `costN?_env_congr` is NOT on this
path — measured, not assumed. -/
theorem ge2021UnlookPhaseup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE kLE kHE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (Wv kL kH tOffv : Nat)
    (hW : WE.eval eenv aenv = Wv) (hkL : kLE.eval eenv aenv = kL)
    (hkH : kHE.eval eenv aenv = kH) (hto : toE.eval eenv aenv = tOffv) :
    (elabAt geGadgets aenv (f + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (phaseupCost Wv kL kH tOffv tb) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := ge2021UnlookPhaseup_defines
  have hsub : d.body.substE (d.params.zip
      ([WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = phBody (.lit (WE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)) (.lit (psE.eval eenv aenv))
          (.lit (slE.eval eenv aenv)) (.lit (ssE.eval eenv aenv)) (.lit (kLE.eval eenv aenv))
          (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv)) (.lit (phE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv ((f + 10) + 2) eenv
    (Circ.call "ge2021UnlookPhaseup"
      [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + 10) hfind
    [WE, pbE, psE, slE, ssE, kLE, kHE, plE, phE, toE, cbE] hm rfl hsub
    (fun i => ({ cliff := 2 + 3 * czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb,
                 meas := 1 } : Cost)) ?cell) ?_
  case cell =>
    intro i
    rw [show f + 10 = f + 9 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 9 = f + 8 + 1 from rfl, FormalRV.QParam.elab_seq,
        show f + 8 = f + 7 + 1 from rfl, FormalRV.QParam.elab_cif,
        show f + 7 = f + 6 + 1 from rfl, FormalRV.QParam.elab_seq]
    have hmpf := maskedPhaseFlips_elab_cost (aenv := aenv)
      (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv) lenv f
      (.lit (kLE.eval eenv aenv)) (.lit (kHE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
      (.lit (phE.eval eenv aenv))
      (.add (.mul (.lit (toE.eval eenv aenv))
              (.mul (.lit (WE.eval eenv aenv)) (.pow (.lit 2) (.lit (kLE.eval eenv aenv)))))
            (.mul (.var "i") (.pow (.lit 2) (.lit (kLE.eval eenv aenv)))))
      (MapExpr.gen (.var "#i")) rfl tb hT kL kH
      (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL)
      (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hkL) (by simpa [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand] using hkH)
      (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hkL, hW, hto])
    refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ cliff := 1 } : Cost)) rfl
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq (x := ({ meas := 1 } : Cost)) rfl
        (show (Circ.cif _ (Circ.seq
            (elabAt geGadgets aenv (f + 6)
              (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv)
              (Circ.call "maskedPhaseFlips" _ (MapExpr.gen (.var "#i"))))
            (elabAt geGadgets aenv (f + 6)
              (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv) (Circ.X _)))).costN? 0 lenv aenv
          = some ({ cliff := 3 * czMaskedN kL kH (tOffv * (Wv * 2 ^ kL) + i * 2 ^ kL) tb + 1 }
                    : Cost) from ?_))) ?_
    · show (Circ.seq _ _).costN? 0 lenv aenv = _
      refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hmpf
        (show (elabAt geGadgets aenv (f + 6)
            (("i", (GExpr.lit 0).eval eenv aenv + i) :: eenv)
            (Circ.X (phPos (.lit (pbE.eval eenv aenv)) (.lit (ssE.eval eenv aenv))
              (.lit (slE.eval eenv aenv)) (.lit (psE.eval eenv aenv))))).costN? 0 lenv aenv
          = some ({ cliff := 1 } : Cost) from rfl)) ?_
      simp only [Option.some_inj, maskedPhaseFlipsCost,
        FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
    · simp only [Option.some_inj, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
      all_goals (and_intros <;> first | trivial | omega)
  · have hn : (GExpr.lit (WE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = Wv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand, hW]
    rw [hn]
    simp only [Option.some_inj, phaseupCost, czUnlookN, Cost.mk.injEq]
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum]
    omega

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

def unlookCost (Wv wv tOffv : Nat) (tb : Nat → Nat) : Cost :=
  { t := 7 * toffPhaseupN wv, toff := toffPhaseupN wv,
    cliff := cliffUnlookN Wv wv tOffv tb, meas := measUnlookN Wv wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE FIVE-WAY `.seq`, PRICED.**  ⚠ `hw2 : 2 ≤ wv` is the CIRCUIT half's hypothesis
only — see §19's header. -/
theorem ge2021Unlookup_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (tb : Nat → Nat) (hT : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (Wv wv tOffv : Nat)
    (hW : WE.eval eenv aenv = Wv) (hw : wE.eval eenv aenv = wv)
    (hto : toE.eval eenv aenv = tOffv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 16) eenv
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m)).costN? 0 lenv aenv
      = some (unlookCost Wv wv tOffv tb) := by
  subst hW; subst hw; subst hto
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
          (MapExpr.gen (.var "#i")) rfl tb hT
          (WE.eval eenv aenv) (wE.eval eenv aenv / 2)
          (wE.eval eenv aenv - wE.eval eenv aenv / 2) (toE.eval eenv aenv) rfl rfl rfl rfl)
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

/-- ★★★★ **`ge2021Unlookup`'s `resource` COLUMN HOLDS.**  All FIVE declared keys are `specCostOK`
keys, so nothing here reads as `True`.  ⚠ NO hypothesis on `wv` — the SPEC half is true at every
width, including the `wv = 1` the circuit half cannot price. -/
theorem ge2021Unlookup_R_count_parsed (dim Wv wv tOffv : Nat) (tb : Nat → Nat) :
    specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (unlookCost Wv wv tOffv tb) := by
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_W dim Wv wv tOffv tb
  have lw : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "w")
      = ((wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_w dim Wv wv tOffv tb
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxU dim Wv wv tOffv tb) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; exact lookU_tOff dim Wv wv tOffv tb
  have larr : ∀ j, (geCtxU dim Wv wv tOffv tb).lookupArr "Tbar" j = ((tb j : ℕ) : ℂ) :=
    geCtxU_lookupTbar dim Wv wv tOffv tb
  have htoff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (SExpr.app "toffPhaseup" [.var "w"]) = ((toffPhaseupN wv : ℕ) : ℂ) :=
    toffPhaseup_value 61 _ _ wv lw
  have hcliff : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"])
      = ((cliffUnlookN Wv wv tOffv tb : ℕ) : ℂ) :=
    cliffUnlookup_value 59 _ _ _ _ Wv wv tOffv tb lW lw lt larr
  have hmeas : SExpr.evalF geDefs 64 (geCtxU dim Wv wv tOffv tb)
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
  · exact toI_of_natCast_eq (m := cliffUnlookN Wv wv tOffv tb) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit', unlookCost])
  · exact toI_of_natCast_eq (m := measUnlookN Wv wv) hmeas

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem ge2021Unlookup_R_count_parsed_holds (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (WE pbE psE slE ssE wE abE plE phE toE cbE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hW : WE.eval env [("Tbar", tb)] = Wv) (hw : wE.eval env [("Tbar", tb)] = wv)
    (hto : toE.eval env [("Tbar", tb)] = tOffv) :
    SpecCost env [("Tbar", tb)]
      (elabAt geGadgets [("Tbar", tb)] (off + 16) env
        (Circ.call "ge2021Unlookup"
          [WE, pbE, psE, slE, ssE, wE, abE, plE, phE, toE, cbE] m))
      geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb) :=
  Meaning.SpecCost.intro
    (ge2021Unlookup_elab_cost env env off WE pbE psE slE ssE wE abE plE phE toE cbE m hm tb rfl
      Wv wv tOffv hW hw hto hw2)
    (ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb)

/-! ### §19f ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`ge2021Unlookup` at `W = 3, posBase = 20, posStride = 1, segLen = 3, segStride = 3, w = 2,
addrBase = 0, ppLow = 2, ppHigh = 4, tOff = 0, cb = 0`, `dim = 64`, table `fun j => (7j+3)%8`.
`halfLo 2 = 1`, `halfHi 2 = 1`, `2^1 = 2`, and `posWire(20,1,3,3,i) = 20 + 3·(i//3) + 1·(i%3)`
gives `20, 21, 22`:

* `0 < W` — `0 < 3` ✓ · `0 < w` — `0 < 2` ✓ · `0 < segLen` — `0 < 3` ✓ · `0 < posStride` ✓;
* the position wires are pairwise distinct — `{20,21,22}` ✓;
* `posWire u ≠ ppLow + S` for `S < 2` — `{20,21,22} ∩ {2,3} = ∅` ✓;
* `posWire u ≠ ppHigh + S` for `S < 2` — `{20,21,22} ∩ {4,5} = ∅` ✓;
* `posWire u ≠ addrBase + j` for `j < 2` — `{20,21,22} ∩ {0,1} = ∅` ✓;
* `posWire u < dim` — `22 < 64` ✓;
* `addrBase + w ≤ ppLow` — `0 + 2 ≤ 2` ✓;
* `ppLow + 2^halfLo(w) ≤ ppHigh` — `2 + 2 ≤ 4` ✓;
* `ppHigh + 2^halfHi(w) ≤ dim` — `4 + 2 = 6 ≤ 64` ✓.

★ And `2 ≤ w` — the CIRCUIT half's extra hypothesis — holds at `w = 2`, so the witness is a point
BOTH halves admit.  ⚠ The cost is NONZERO on two keys (`cliff := 35`, `meas := 3`), read off the
elaborator, not asserted. -/

theorem ge2021Unlookup_circuit_costs_thirtyfive_clifford :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 40 []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = some { cliff := 35, meas := 3 } := rfl

/-- ★ THE SECOND WIDTH — `w = 4, W = 5, tOff = 1`, where the Toffoli and `t` keys are NONZERO too
(`halfLo 4 = halfHi 4 = 2`, `toffPP 2 = 1`). -/
theorem ge2021Unlookup_circuit_costs_two_toffoli_at_width_four :
    Circ.cost? [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 60 []
        (Circ.call "ge2021Unlookup"
          [.lit 5, .lit 40, .lit 1, .lit 5, .lit 5, .lit 4, .lit 0, .lit 4, .lit 8, .lit 1,
           .lit 0] MapExpr.idM))
      = some { t := 14, toff := 2, cliff := 128, meas := 7 } := rfl

theorem ge2021Unlookup_column_is_satisfiable :
    SpecCost [] [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] (0 + 16) []
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      geUnlookReq geDefs 64 (geCtxU 64 3 2 0 (fun j => (7 * j + 3) % 8)) :=
  ge2021Unlookup_R_count_parsed_holds 64 3 2 0 (fun j => (7 * j + 3) % 8) (by omega) [] 0
    (.lit 3) (.lit 20) (.lit 1) (.lit 3) (.lit 3) (.lit 2) (.lit 0) (.lit 2) (.lit 4) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl rfl

/-! ### §19g ⚠⚠ THE NEGATIVE CONTROLS -/

/-- ⚠⚠ **AT ZERO FUEL THE CALL SURVIVES AND `Circ.cost?` REFUSES** — which is what makes the `∃`
inside `SpecCost` load-bearing on THIS unit's own subject term. -/
theorem ge2021Unlookup_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("Tbar", fun j => (7 * j + 3) % 8)]
      (elabAt geGadgets [("Tbar", fun j => (7 * j + 3) % 8)] 0 env
        (Circ.call "ge2021Unlookup"
          [.lit 3, .lit 20, .lit 1, .lit 3, .lit 3, .lit 2, .lit 0, .lit 2, .lit 4, .lit 0,
           .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A TABLE-BLIND COST IS REFUTED BY THIS VERY COLUMN.**  Had `geCtxU` been `ctxOf` alone, the
`Σ` inside `czUnlookup` would have read every `Tbar[…]` as `0` and the `clifford` key would have come
out `cliffUnlookN` with its `3·czUnlookup` term deleted — which this says is FALSE whenever the
window has a set bit. -/
theorem ge2021Unlookup_refutes_a_table_blind_cost (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hnz : czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
        { unlookCost Wv wv tOffv tb with
          cliff := cliffUnlookN Wv wv tOffv tb
                     - 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tb } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffUnlookup" [.var "W", .var "w", .var "tOff"]))
        ∈ geUnlookReq.resource := by
    rw [ge2021Unlookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [unlookCost, cliffUnlookN] at h2
  omega

/-- ⚠ …and a cost that gets the `meas` key wrong by the two `powerProductRelease` bands is refuted
too.  ★ `measUnlookup` is `W + measPPRelease(halfLo) + measPPRelease(halfHi)`, and the second and
third summands are exactly what the `.prog`'s own §RECORD note says had to be added to every
stride. -/
theorem ge2021Unlookup_refutes_a_release_blind_meas (dim Wv wv tOffv : Nat) (tb : Nat → Nat)
    (hnz : (2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≠ 0) :
    ¬ specCostOK geUnlookReq geDefs 64 (geCtxU dim Wv wv tOffv tb)
        { unlookCost Wv wv tOffv tb with meas := Wv } := by
  intro h
  have hgood := ge2021Unlookup_R_count_parsed dim Wv wv tOffv tb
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
#print axioms czMasked_value_gen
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
#print axioms ge2021Unlookup_circuit_costs_thirtyfive_clifford
#print axioms ge2021Unlookup_circuit_costs_two_toffoli_at_width_four
#print axioms ge2021Unlookup_unelaborated_call_refuses_to_price
#print axioms ge2021Unlookup_refutes_a_table_blind_cost
#print axioms ge2021Unlookup_refutes_a_release_blind_meas

/-! ## §20 ★★★★★★ `gLaRunwayAt` — **THE LOOKUP-ADDITION, AND THE FIRST COLUMN OVER *TWO* TABLES**

Three-way `.seq` of calls, and after §19 all three sub-columns are proved: `unaryQROMSegCoh` ✅ §15,
`gRunwayAdd` ✅ §11, `ge2021Unlookup` ✅ §19.

## ⚠⚠ THE CONTEXT CARRIES `T` **AND** `Tbar` — TWO TABLES, READ BY TWO DIFFERENT SUB-UNITS

`cliffQROM` reads `T` (the lookup table) and `cliffUnlookup` reads `Tbar` (the unlookup mask).  A
context carrying only one of them silently reads the other as the constant `0` — the
`arrRowPop_is_not_table_blind` defect, now with two ways to happen.  `geCtxL` carries both, the
circuit's `ArrEnv` carries both, and `gLaRunwayAt_refutes_a_qrom_table_blind_cost` /
`_refutes_an_unlookup_table_blind_cost` are the two checks that each `Σ` is load-bearing
SEPARATELY.

## ★★ THE TRANSCRIPTION COST AGAIN — §15's THREE VALUE LEMMAS ARE PINNED TO `geCtxQ`

`toffQROM_value` / `measQROM_value` / `cliffQROM_value` are stated at `geCtxQ`, a four-name context
whose only array is `T`, and `gLaRunwayAt`'s line reaches `cliffQROM` at the ARGUMENTS
`(w, W, 0, tOff)` — a literal `0` for `base`, and in a context that also carries `Tbar`.  §20a
re-derives all three `Ctx`-GENERALLY, exactly as §19b did for §12's and §13's.  Likewise §11's
`runwayAdd_value` (pinned to `geCtxR`).

## ⚠ ONE NONLINEAR STEP, AND IT IS WHY `runwayAddCost` IS SPELLED THE WAY IT IS

The `t` key needs `pc·(14·pl) = 7·(pc·(2·pl))`, which is NONLINEAR in `pc` and `pl` and which
`omega` refuses.  §11's docstring already explains that `runwayAddCost` is spelled `pc * (14 * pl)`
so that ITS last step is structural; here the identity is handed to `omega` as a `ring`-proved
hypothesis, so `omega` sees two atoms related by a factor of 7 and stays linear.

## ⚠ THE FUEL IS `f + 6·w + 20`, and the sub-calls sit at `f + 4` (QROM, whose own `+6·d+14` is
the composition slack §15 was stated for), `f + 6·w + 6` (`gRunwayAdd`) and `f + 6·w + 1` (§19).
That clears the ladder's measured floor of `6·w + 6` with margin 14.

## ⚠ `2 ≤ w` IS INHERITED FROM §19's CIRCUIT HALF, NOT ADDED HERE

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
/-- ★★★★★ **§15's `cliffQROM_value`, AT AN ARBITRARY `Ctx` AND ARBITRARY ARGUMENTS.**  The `base`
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
/-- ★★★★ **§11's `runwayAdd_value`, `Ctx`-GENERAL.**  Same "one proof, two keys" parametricity in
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

def cliffLookupAddN (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Nat :=
  (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p)
    + cliffUnlookN Wv wv tOffv tB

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
    (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hw : ∀ f, SExpr.evalF geDefs f c WE = ((wv : ℕ) : ℂ))
    (hWW : ∀ f, SExpr.evalF geDefs f c WWE = ((Wv : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c BE = ((b : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c GE = ((g : ℕ) : ℂ))
    (hP : ∀ f, SExpr.evalF geDefs f c PE = ((p : ℕ) : ℂ))
    (hTO : ∀ f, SExpr.evalF geDefs f c TOE = ((tOffv : ℕ) : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 6) c (SExpr.app "cliffLookupAdd" [WE, WWE, BE, GE, PE, TOE])
      = ((cliffLookupAddN wv Wv b g p tOffv tT tB : ℕ) : ℂ) := by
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
  have larrB : ∀ j, c1.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrB j
  exact evalF_add_nat geDefs (F + 5) c1 _ _
    ((7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) + ((b + g - 1) / g) * (4 * p))
    (cliffUnlookN Wv wv tOffv tB)
    (evalF_add_nat geDefs (F + 5) c1 _ _
      (7 * (2 ^ wv - 1) + qromLeafSum Wv tOffv tT 0 wv) (((b + g - 1) / g) * (4 * p))
      (cliffQROM_value_gen (F + 2) c1 _ _ _ _ wv Wv 0 tOffv tT (lw (F + 4)) (lWW (F + 4))
        (evalF_lit_any geDefs (F + 4) c1 0) (lt (F + 4)) larrT)
      (runwayAdd_value_gen (F + 2) c1 _ _ _ b g p hbg "cliffRunwayAdd" "cliffRelocAdder" 4
        cliffRunwayAdd_lookup cliffRelocAdder_lookup lb lg lp))
    (cliffUnlookup_value F c1 _ _ _ Wv wv tOffv tB lWW lw lt larrB)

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

/-- `runBase + pieceCount(bits, gSep)·pieceLen`, spelled INLINE as the `.prog` must. -/
abbrev laRunPieces (RB BITS GS PL : GExpr) : GExpr :=
  .add RB (.mul (.div (.sub (.add BITS GS) (.lit 1)) GS) PL)

abbrev laRunwayBody (WE WWE BITS GS PL AB NB PLo PHi RB CT TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "unaryQROMSegCoh"
      [WE, WWE, AB, NB, laRunPieces RB BITS GS PL, .lit 1, GS, .add PL (.lit 1), CT, .lit 0,
       TO, CB] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "gRunwayAdd" [BITS, GS, PL, RB] (MapExpr.gen (.var "#i")))
      (Circ.call "ge2021Unlookup"
        [WWE, laRunPieces RB BITS GS PL, .lit 1, GS, .add PL (.lit 1), WE, AB, PLo, PHi, TO,
         .sub (.add CB (.pow (.lit 2) WE)) (.lit 1)] (MapExpr.gen (.var "#i"))))

theorem gLaRunwayAt_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gLaRunwayAt" = some d
      ∧ d.params = ["w", "W", "bits", "gSep", "pieceLen", "addrBase", "ancBase", "ppLow",
                    "ppHigh", "runBase", "ctrl", "tOff", "cb"]
      ∧ d.body = laRunwayBody (.var "w") (.var "W") (.var "bits") (.var "gSep") (.var "pieceLen")
                   (.var "addrBase") (.var "ancBase") (.var "ppLow") (.var "ppHigh")
                   (.var "runBase") (.var "ctrl") (.var "tOff") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def laRunwayCost (wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN wv b g p, toff := toffLookupAddN wv b g p,
    cliff := cliffLookupAddN wv Wv b g p tOffv tT tB, meas := measLookupAddN wv Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE THREE-WAY `.seq`, PRICED.**  ⚠ `hw2 : 2 ≤ wv` is inherited from §19's circuit
half; the SPEC half below carries no width hypothesis. -/
theorem gLaRunwayAt_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (wv Wv b g p tOffv : Nat)
    (hw : wE.eval eenv aenv = wv) (hW : WE.eval eenv aenv = Wv)
    (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hto : toE.eval eenv aenv = tOffv) (hw2 : 2 ≤ wv) :
    (elabAt geGadgets aenv (f + 6 * wv + 20) eenv
        (Circ.call "gLaRunwayAt"
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m)).costN? 0 lenv aenv
      = some (laRunwayCost wv Wv b g p tOffv tT tB) := by
  subst hw; subst hW; subst hb; subst hg; subst hp; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRunwayAt_defines
  have hsub : d.body.substE (d.params.zip
      ([wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRunwayBody (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (abE.eval eenv aenv)) (.lit (nbE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
          (.lit (phE.eval eenv aenv)) (.lit (rbE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (toE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  show (elabAt geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19 + 1) eenv
    (Circ.call "gLaRunwayAt"
      [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + 6 * (wE.eval eenv aenv) + 19) eenv hfind
        [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] hm, hsub,
      show f + 6 * (wE.eval eenv aenv) + 19 = f + 6 * (wE.eval eenv aenv) + 18 + 1 from rfl,
      FormalRV.QParam.elab_seq,
      show f + 6 * (wE.eval eenv aenv) + 18 = f + 6 * (wE.eval eenv aenv) + 17 + 1 from rfl,
      FormalRV.QParam.elab_seq]
  have hq := unaryQROM_elab_cost (aenv := aenv) tT hTT (WE.eval eenv aenv)
    (wE.eval eenv aenv) 0 (toE.eval eenv aenv) (f + 4) eenv lenv
    (.lit (wE.eval eenv aenv)) (.lit (WE.eval eenv aenv)) (.lit (abE.eval eenv aenv))
    (.lit (nbE.eval eenv aenv))
    (laRunPieces (.lit (rbE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
      (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)))
    (.lit 1) (.lit (gE.eval eenv aenv)) (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (ctE.eval eenv aenv)) (.lit 0) (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl rfl rfl rfl rfl
  rw [show f + 4 + 6 * (wE.eval eenv aenv) + 14 = f + 6 * (wE.eval eenv aenv) + 18 by ring] at hq
  have hu := ge2021Unlookup_elab_cost (aenv := aenv) eenv lenv
    (f + 6 * (wE.eval eenv aenv) + 1)
    (.lit (WE.eval eenv aenv))
    (laRunPieces (.lit (rbE.eval eenv aenv)) (.lit (bE.eval eenv aenv))
      (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv)))
    (.lit 1) (.lit (gE.eval eenv aenv)) (.add (.lit (pE.eval eenv aenv)) (.lit 1))
    (.lit (wE.eval eenv aenv)) (.lit (abE.eval eenv aenv)) (.lit (plE.eval eenv aenv))
    (.lit (phE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
    (.sub (.add (.lit (cbE.eval eenv aenv)) (.pow (.lit 2) (.lit (wE.eval eenv aenv)))) (.lit 1))
    (MapExpr.gen (.var "#i")) rfl tB hTB
    (WE.eval eenv aenv) (wE.eval eenv aenv) (toE.eval eenv aenv) rfl rfl rfl hw2
  rw [show f + 6 * (wE.eval eenv aenv) + 1 + 16
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hu
  have hr := gRunwayAdd_elab_cost (aenv := aenv) eenv lenv (f + 6 * (wE.eval eenv aenv) + 6)
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (rbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl
    ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv) (pE.eval eenv aenv)
    rfl rfl
  rw [show f + 6 * (wE.eval eenv aenv) + 6 + 11
        = f + 6 * (wE.eval eenv aenv) + 17 by ring] at hr
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hq
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hr hu)) ?_
  -- ⚠ THE ONE NONLINEAR IDENTITY, handed to `omega` as an atom relation rather than left to it.
  have hmul : (bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
        * (14 * pE.eval eenv aenv)
      = 7 * ((bE.eval eenv aenv + gE.eval eenv aenv - 1) / gE.eval eenv aenv
              * (2 * pE.eval eenv aenv)) := by ring
  simp only [Option.some_inj, laRunwayCost, toffLookupAddN, cliffLookupAddN, measLookupAddN,
    qromCost, runwayAddCost, unlookCost, toffPhaseupN,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

/-! ### §20d THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ SIX names AND **TWO** tables.  `ctxOf` alone would read both `Σ`s as `0`. -/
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
/-- ★★★★ **`gLaRunwayAt`'s `resource` COLUMN HOLDS.**  All five declared keys are `specCostOK` keys.
⚠ `hbg : 1 ≤ bits + gSep` is `ceilDiv`'s ℕ-subtraction precondition, and the block's own
`requires 0 < gSep` is strictly stronger — it is CARRIED, not added. -/
theorem gLaRunwayAt_R_count_parsed (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) :
    specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
      (laRunwayCost wv Wv b g p tOffv tT tB) := by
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
      = ((cliffLookupAddN wv Wv b g p tOffv tT tB : ℕ) : ℂ) :=
    cliffLookupAdd_value 58 _ _ _ _ _ _ _ wv Wv b g p tOffv tT tB hbg lw lW lb lg lp lt
      (geCtxL_lookupT dim wv Wv b g p tOffv tT tB) (geCtxL_lookupTbar dim wv Wv b g p tOffv tT tB)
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
  · exact toI_of_natCast_eq (m := cliffLookupAddN wv Wv b g p tOffv tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLookupAddN wv Wv) hmeas

/-- ★★★★★★ **THE COLUMN, WELDED.** -/
theorem gLaRunwayAt_R_count_parsed_holds (dim wv Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ wv) (env : VarEnv) (off : Nat)
    (wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE : GExpr)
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
          [wE, WE, bE, gE, pE, abE, nbE, plE, phE, rbE, ctE, toE, cbE] m))
      geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB) :=
  Meaning.SpecCost.intro
    (gLaRunwayAt_elab_cost env env off wE WE bE gE pE abE nbE plE phE rbE ctE toE cbE m hm
      tT tB rfl rfl wv Wv b g p tOffv hw hW hb hg hp hto hw2)
    (gLaRunwayAt_R_count_parsed dim wv Wv b g p tOffv tT tB hbg)

/-! ### §20e ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gLaRunwayAt` at `w = 2, W = 3, bits = 4, gSep = 2, pieceLen = 2, addrBase = 10, ancBase = 12,
ppLow = 14, ppHigh = 16, runBase = 0, ctrl = 18, tOff = 0, cb = 0`, `dim = 64`.
`pieceCount(4,2) = ⌈4/2⌉ = 2`, `regWidth(4,2,2) = 2·(2·2+1) = 10`, `halfLo 2 = halfHi 2 = 1`,
`2^1 = 2`:

* `0 < gSep` — `0 < 2` ✓ · `0 < pieceLen` — `0 < 2` ✓ · `0 < w` — `0 < 2` ✓ · `0 < W` — `0 < 3` ✓;
* `gSep ≤ pieceLen` — `2 ≤ 2` ✓;
* `W ≤ gSep·pieceCount(bits,gSep)` — `3 ≤ 2·2 = 4` ✓;
* `runBase + regWidth ≤ addrBase` — `0 + 10 ≤ 10` ✓;
* `addrBase + w ≤ ancBase` — `10 + 2 ≤ 12` ✓;
* `ancBase + w ≤ ppLow` — `12 + 2 ≤ 14` ✓;
* `ppLow + 2^halfLo(w) ≤ ppHigh` — `14 + 2 ≤ 16` ✓;
* `ppHigh + 2^halfHi(w) ≤ ctrl` — `16 + 2 ≤ 18` ✓;
* `ctrl < dim` — `18 < 64` ✓.

★ `2 ≤ w` (§19's circuit-half hypothesis) and `1 ≤ bits + gSep` (`ceilDiv`'s) hold too, so the
witness is a point EVERY hypothesis in the chain admits.  ⚠ The cost is NONZERO on FOUR keys.
★ The two tables are DIFFERENT and neither is bit-symmetric (`T = (7j+3)%8`, `Tbar = (5j+1)%8`), so
a proof that confused them would not close. -/

theorem gLaRunwayAt_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 60 []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 73, meas := 6 } := rfl

theorem gLaRunwayAt_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * 2 + 20) []
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      geLaRunwayReq geDefs 64
      (geCtxL 64 2 3 4 2 2 0 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gLaRunwayAt_R_count_parsed_holds 64 2 3 4 2 2 0
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 2) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 10) (.lit 12) (.lit 14) (.lit 16) (.lit 0)
    (.lit 18) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl

/-! ### §20f ⚠⚠ THE NEGATIVE CONTROLS — **ONE PER TABLE** -/

theorem gLaRunwayAt_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRunwayAt"
          [.lit 2, .lit 3, .lit 4, .lit 2, .lit 2, .lit 10, .lit 12, .lit 14, .lit 16, .lit 0,
           .lit 18, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A `T`-BLIND `clifford` IS REFUTED** — the `cliffQROM` half of the key. -/
theorem gLaRunwayAt_refutes_a_qrom_table_blind_cost (dim wv Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) (hnz : qromLeafSum Wv tOffv tT 0 wv ≠ 0) :
    ¬ specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
        { laRunwayCost wv Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN wv Wv b g p tOffv tT tB - qromLeafSum Wv tOffv tT 0 wv } := by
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

/-- ⚠⚠ **AND A `Tbar`-BLIND `clifford` IS REFUTED SEPARATELY** — the `cliffUnlookup` half.  Two
tables, two ways to be blind; one control cannot see both. -/
theorem gLaRunwayAt_refutes_an_unlookup_table_blind_cost (dim wv Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tB ≠ 0) :
    ¬ specCostOK geLaRunwayReq geDefs 64 (geCtxL dim wv Wv b g p tOffv tT tB)
        { laRunwayCost wv Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN wv Wv b g p tOffv tT tB
                     - 3 * czUnlookN Wv (wv / 2) (wv - wv / 2) tOffv tB } := by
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
  simp only [laRunwayCost, cliffLookupAddN, cliffUnlookN] at h2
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
#print axioms gLaRunwayAt_refutes_an_unlookup_table_blind_cost

/-! ## §21 ★★★★★ `gLaRwAtLoaded` — **PURE COMPOSITION, AND THE `2·wExp + 2·wMul` IS THE FOUR COPIES**

Five-way `.seq`: `copyWindowTo` ✅ ×2, `gLaRunwayAt` (§20), `copyWindowTo` ✅ ×2.  The
`2·wExp + 2·wMul` in the `clifford` line is EXACTLY those four calls (`wExp + wMul + wMul + wExp`)
— it is not a fudge term, and the census reading that made it visible was `cliff = 77` here against
`gLaRunwayAt`'s `73`, difference `4 = 2·1 + 2·1`.

⚠ THE SPEC HALF NEEDS NO NEW VALUE LEMMA.  §20b's three are stated at an ARBITRARY argument
`SExpr`, so they apply at `wExp + wMul` unchanged — which is the whole point of having written them
`Ctx`-generally rather than pinned.

⚠ FUEL `f + 6·(wExp+wMul) + 24`: the four copies at `f + 6w + 19`, `f + 6w + 18`, `f + 6w + 16`,
`f + 6w + 16` and `gLaRunwayAt` at `f`.  Measured floor `6·w + 10`; margin 14. -/

noncomputable def geCtxLd (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("tOff", tOffv)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxLd_vars (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("tOff", ((tOffv : ℕ) : ℂ))] := rfl

theorem geCtxLd_lookupT (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxLd]

theorem geCtxLd_lookupTbar (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) (j : Nat) :
    (geCtxLd dim weV wmV Wv b g p tOffv tT tB).lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxLd]

/-- `zoneBase(addrZone, wExp, wMul, k)`, spelled INLINE as a `.prog` body must (§9.3). -/
abbrev ldZone (AZ WE WM K : GExpr) : GExpr :=
  .add AZ (.mul K (.add (.add (.mul (.lit 2) (.add WE WM))
                              (.pow (.lit 2) (.div (.add WE WM) (.lit 2))))
                        (.pow (.lit 2) (.sub (.add WE WM) (.div (.add WE WM) (.lit 2))))))

/-- ⚠ the `m` parameter does NOT occur in the body — it is carried for the `spec` block's `tOff`
    arithmetic only, so this takes fifteen `GExpr`s, not sixteen. -/
abbrev laRwAtBody (WE WM WW BITS GS PL SB TB AZ EB EW K CT TO CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "copyWindowTo" [WE, EB, EW, ldZone AZ WE WM K] (MapExpr.gen (.var "#i")))
    (Circ.seq
      (Circ.call "copyWindowTo" [WM, SB, K, .add (ldZone AZ WE WM K) WE]
        (MapExpr.gen (.var "#i")))
      (Circ.seq
        (Circ.call "gLaRunwayAt"
          [.add WE WM, WW, BITS, GS, PL,
           ldZone AZ WE WM K,
           .add (ldZone AZ WE WM K) (.add WE WM),
           .add (ldZone AZ WE WM K) (.mul (.lit 2) (.add WE WM)),
           .add (.add (ldZone AZ WE WM K) (.mul (.lit 2) (.add WE WM)))
                (.pow (.lit 2) (.div (.add WE WM) (.lit 2))),
           TB, CT, TO, CB] (MapExpr.gen (.var "#i")))
        (Circ.seq
          (Circ.call "copyWindowTo" [WM, SB, K, .add (ldZone AZ WE WM K) WE]
            (MapExpr.gen (.var "#i")))
          (Circ.call "copyWindowTo" [WE, EB, EW, ldZone AZ WE WM K]
            (MapExpr.gen (.var "#i"))))))

theorem gLaRwAtLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gLaRwAtLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "srcBase", "tgtBase",
                    "addrZone", "eBase", "eWin", "m", "k", "ctrl", "tOff", "cb"]
      ∧ d.body = laRwAtBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "srcBase") (.var "tgtBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "k") (.var "ctrl") (.var "tOff")
                   (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def laRwAtCost (weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLookupAddN (weV + wmV) b g p,
    toff := toffLookupAddN (weV + wmV) b g p,
    cliff := 2 * weV + 2 * wmV + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB,
    meas := measLookupAddN (weV + wmV) Wv }

set_option maxHeartbeats 1000000 in
theorem gLaRwAtLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p tOffv : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hto : toE.eval eenv aenv = tOffv)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 24) eenv
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
          0 lenv aenv
      = some (laRwAtCost weV wmV Wv b g p tOffv tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hto
  obtain ⟨d, hfind, hparams, hbody⟩ := gLaRwAtLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = laRwAtBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
          (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
          (.lit (pE.eval eenv aenv)) (.lit (sbE.eval eenv aenv)) (.lit (tbE.eval eenv aenv))
          (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv))
          (.lit (kE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv (f + W6 + 23 + 1) eenv
    (Circ.call "gLaRwAtLoaded"
      [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m)).costN?
      0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv (f + W6 + 23) eenv hfind
        [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] hm, hsub,
      show f + W6 + 23 = f + W6 + 22 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 22 = f + W6 + 21 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 21 = f + W6 + 20 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + W6 + 20 = f + W6 + 19 + 1 from rfl, FormalRV.QParam.elab_seq]
  have hla := gLaRunwayAt_elab_cost (aenv := aenv) eenv lenv f
    (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))
    (.lit (WE.eval eenv aenv)) (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv))
    (.lit (pE.eval eenv aenv))
    (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
    (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))))
    (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.mul (.lit 2) (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))))
    (.add (.add (ldZone (.lit (azE.eval eenv aenv)) (.lit (weE.eval eenv aenv))
      (.lit (wmE.eval eenv aenv)) (.lit (kE.eval eenv aenv)))
      (.mul (.lit 2) (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))))
      (.pow (.lit 2) (.div (.add (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)))
        (.lit 2))))
    (.lit (tbE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (toE.eval eenv aenv))
    (.lit (cbE.eval eenv aenv)) (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv + wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (toE.eval eenv aenv) rfl rfl rfl rfl rfl rfl hw2
  rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 20 = f + W6 + 20 from by
        rw [hW6]] at hla
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (copyWindowTo_elab_cost eenv lenv (f + W6 + 19) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
      (weE.eval eenv aenv) rfl)
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (copyWindowTo_elab_cost eenv lenv (f + W6 + 18) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
        (wmE.eval eenv aenv) rfl)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq hla
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (copyWindowTo_elab_cost eenv lenv (f + W6 + 16) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
            (wmE.eval eenv aenv) rfl)
          (copyWindowTo_elab_cost eenv lenv (f + W6 + 16) _ _ _ _ (MapExpr.gen (.var "#i")) rfl
            (weE.eval eenv aenv) rfl))))) ?_
  simp only [Option.some_inj, laRwAtCost, laRunwayCost, copyWindowCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  all_goals (and_intros <;> first | trivial | omega)

theorem gLaRwAtLoaded_resource_is_the_parse :
    geLaRwAtReq.resource =
      [ (ResKey.toffoli,
         .app "toffLookupAdd"
           [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      , (ResKey.t, .mul (.lit 7)
          (.app "toffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
           (.app "cliffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
              .var "pieceLen", .var "tOff"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"]) ] := rfl

set_option maxHeartbeats 1000000 in
theorem gLaRwAtLoaded_R_count_parsed (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) :
    specCostOK geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (laRwAtCost weV wmV Wv b g p tOffv tT tB) := by
  have lwe : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "wExp")
      = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "wMul")
      = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lW : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "W")
      = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lb : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "bits")
      = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lg : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "gSep")
      = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lp : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lt : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB) (.var "tOff")
      = ((tOffv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [Ctx.lookupVar, geCtxLd_vars]
  have lws : ∀ f, SExpr.evalF geDefs f (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (.add (.var "wExp") (.var "wMul")) = ((weV + wmV : ℕ) : ℂ) := by
    intro f
    exact evalF_add_nat geDefs f _ _ _ weV wmV (lwe f) (lwm f)
  have htoff : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 _ _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp
  have hcliff : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "cliffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "tOff"])
      = ((cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB : ℕ) : ℂ) :=
    cliffLookupAdd_value 58 _ _ _ _ _ _ _ (weV + wmV) Wv b g p tOffv tT tB hbg lws lW lb lg lp lt
      (geCtxLd_lookupT dim weV wmV Wv b g p tOffv tT tB)
      (geCtxLd_lookupTbar dim weV wmV Wv b g p tOffv tT tB)
  have hmeas : SExpr.evalF geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
      (SExpr.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])
      = ((measLookupAddN (weV + wmV) Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 _ _ _ (weV + wmV) Wv lws lW
  intro key val hmem
  rw [gLaRwAtLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLookupAddN (weV + wmV) b g p) htoff
  · refine toI_of_natCast_eq (m := 7 * toffLookupAddN (weV + wmV) b g p) ?_
    rw [evalF_mul', evalF_lit', htoff]
    show _ = ((7 * toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ)
    push_cast; ring
  · refine toI_of_natCast_eq
      (m := 2 * weV + 2 * wmV + cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB) ?_
    exact evalF_add_nat geDefs 64 _ _ _ (2 * weV + 2 * wmV)
      (cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB)
      (evalF_add_nat geDefs 64 _ _ _ (2 * weV) (2 * wmV)
        (evalF_mul_nat geDefs 64 _ _ _ 2 weV (evalF_lit_any geDefs 64 _ 2) (lwe 64))
        (evalF_mul_nat geDefs 64 _ _ _ 2 wmV (evalF_lit_any geDefs 64 _ 2) (lwm 64)))
      hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLookupAddN (weV + wmV) Wv) hmeas

theorem gLaRwAtLoaded_R_count_parsed_holds (dim weV wmV Wv b g p tOffv : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hto : toE.eval env [("T", tT), ("Tbar", tB)] = tOffv) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 24) env
        (Circ.call "gLaRwAtLoaded"
          [weE, wmE, WE, bE, gE, pE, sbE, tbE, azE, ebE, ewE, mE, kE, ctE, toE, cbE] m))
      geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB) :=
  Meaning.SpecCost.intro
    (gLaRwAtLoaded_elab_cost env env off weE wmE WE bE gE pE sbE tbE azE ebE ewE mE kE ctE toE
      cbE m hm tT tB rfl rfl weV wmV Wv b g p tOffv hwe hwm hW hb hg hp hto hw2)
    (gLaRwAtLoaded_R_count_parsed dim weV wmV Wv b g p tOffv tT tB hbg)

/-! ### §21a ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gLaRwAtLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2, srcBase = 0,
tgtBase = 10, addrZone = 20, eBase = 28, eWin = 0, m = 0, k = 0, ctrl = 29, tOff = 0, cb = 0`,
`dim = 64`.  `regWidth(4,2,2) = 10`, `zoneStride(1,1) = 2·2 + 2^1 + 2^1 = 8`,
`zoneBase(20,1,1,0) = 20`:

* `0 < wExp` — `0 < 1` ✓ · `0 < wMul` — `0 < 1` ✓;
* `srcBase + k·wMul + i ≠ zoneBase + wExp + j` for `i, j < 1` — `0 ≠ 21` ✓;
* `zoneBase + zoneStride ≤ eBase + eWin·wExp` — `20 + 8 = 28 ≤ 28` ✓;
* `eBase + (eWin+1)·wExp ≤ ctrl` — `28 + 1 = 29 ≤ 29` ✓;
* `tgtBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `srcBase + regWidth ≤ addrZone` — `0 + 10 ≤ 20` ✓;
* `zoneBase + zoneStride ≤ ctrl` — `28 ≤ 29` ✓;
* `ctrl < dim` — `29 < 64` ✓.

★ `2 ≤ wExp + wMul` (inherited from §19) and `1 ≤ bits + gSep` hold too. -/

theorem gLaRwAtLoaded_circuit_costs_eleven_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 80 []
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = some { t := 77, toff := 11, cliff := 77, meas := 6 } := rfl

theorem gLaRwAtLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 24) []
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      geLaRwAtReq geDefs 64
      (geCtxLd 64 1 1 3 4 2 2 0 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gLaRwAtLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 0
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 28)
    (.lit 0) (.lit 0) (.lit 0) (.lit 29) (.lit 0) (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem gLaRwAtLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gLaRwAtLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 28,
           .lit 0, .lit 0, .lit 0, .lit 29, .lit 0, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT FORGETS THE FOUR `copyWindowTo` CALLS IS REFUTED.**  That is the `2·wExp +
2·wMul` term, and this is the check that it is load-bearing rather than decorative. -/
theorem gLaRwAtLoaded_refutes_a_copy_blind_cost (dim weV wmV Wv b g p tOffv : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) (hnz : 0 < weV + wmV) :
    ¬ specCostOK geLaRwAtReq geDefs 64 (geCtxLd dim weV wmV Wv b g p tOffv tT tB)
        { laRwAtCost weV wmV Wv b g p tOffv tT tB with
          cliff := cliffLookupAddN (weV + wmV) Wv b g p tOffv tT tB } := by
  intro h
  have hgood := gLaRwAtLoaded_R_count_parsed dim weV wmV Wv b g p tOffv tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
        (.app "cliffLookupAdd"
          [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
           .var "pieceLen", .var "tOff"])))
        ∈ geLaRwAtReq.resource := by
    rw [gLaRwAtLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [laRwAtCost] at h2
  omega

-- §21 — the loaded lookup addition (2026-08-25)
#print axioms gLaRwAtLoaded_defines
#print axioms gLaRwAtLoaded_elab_cost
#print axioms gLaRwAtLoaded_resource_is_the_parse
#print axioms gLaRwAtLoaded_R_count_parsed
#print axioms gLaRwAtLoaded_R_count_parsed_holds
#print axioms gLaRwAtLoaded_circuit_costs_eleven_toffoli
#print axioms gLaRwAtLoaded_column_is_satisfiable
#print axioms gLaRwAtLoaded_unelaborated_call_refuses_to_price
#print axioms gLaRwAtLoaded_refutes_a_copy_blind_cost

/-! ## §22 ★★★★★★ `gMultiplyAddRwLoaded` — **THE Σ-FOLD: A LOOP WHOSE CELL IS A CALL WITH A MOVING
    ARGUMENT**

Body is `for 0 ≤ k < numWinMul: gLaRwAtLoaded(…, tOff := ((2·m + pass)·numWinMul + k)·tSize, …)`.
The `clifford` line is literally a `.sum`, so the two halves meet as **`Grover.cost_call_forRange_sum`
on the circuit and `evalF_sum_nat` on the spec** — the SAME shape as §19's `czUnlookup`, and the
third and last application of the one technique §10′ named.

★ THE OTHER FOUR KEYS ARE CONSTANT CELLS and fold by `Finset.sum_const`.  ⚠ `costN?_env_congr` is
NOT on this path: `gLaRwAtLoaded_elab_cost` is already stated at an arbitrary `eenv`, so the loop's
cell environment is just another instance.

⚠ **THE `t` KEY IS NONLINEAR AGAIN.**  The circuit folds to `numWinMul · (7 · X)` and the artifact
writes `(7 · numWinMul) · X`; `omega` refuses that, so the identity is `ring`-proved and rewritten
at the ℕ level inside the cast rather than left to the arithmetic tactic.

⚠⚠ **MEASURED INSIDE THE `requires`, AND THE FIRST POINT WAS OUTSIDE IT.**  This block requires
`numWinMul = ceilDiv(pieceCount(bits,gSep)·pieceLen, wMul)`, which at `bits=4, gSep=2, pieceLen=2,
wMul=1` is `ceilDiv(4,1) = 4` — the probe's first reading used `numWinMul = 1` and was therefore a
confident number about a point the block excludes.  ℕ-monus clamps silently; the witness below is
the repaired one. -/

noncomputable def geCtxMA (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) :
    Ctx :=
  { ctxOf geTopReq dim [("wExp", weV), ("wMul", wmV), ("W", Wv), ("bits", b), ("gSep", g),
                        ("pieceLen", p), ("m", mv), ("pass", passv), ("numWinMul", nwm),
                        ("tSize", tsz)] with
    arrs := [("T", fun j => ((tT j : ℕ) : ℂ)), ("Tbar", fun j => ((tB j : ℕ) : ℂ))] }

theorem geCtxMA_vars (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).vars =
      [("dim", ((dim : ℕ) : ℂ)), ("wExp", ((weV : ℕ) : ℂ)), ("wMul", ((wmV : ℕ) : ℂ)),
       ("W", ((Wv : ℕ) : ℂ)), ("bits", ((b : ℕ) : ℂ)), ("gSep", ((g : ℕ) : ℂ)),
       ("pieceLen", ((p : ℕ) : ℂ)), ("m", ((mv : ℕ) : ℂ)), ("pass", ((passv : ℕ) : ℂ)),
       ("numWinMul", ((nwm : ℕ) : ℂ)), ("tSize", ((tsz : ℕ) : ℂ))] := rfl

theorem geCtxMA_lookupT (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (j : Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).lookupArr "T" j
      = ((tT j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxMA]

theorem geCtxMA_lookupTbar (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (j : Nat) :
    (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB).lookupArr "Tbar" j
      = ((tB j : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, geCtxMA]

/-- the per-trip record stride, spelled INLINE as a `.prog` body must (§9.3): it is
`measLookupAdd(wExp+wMul, W)` written out. -/
abbrev maStride (WE WM WW : GExpr) : GExpr :=
  .add (.add (.add (.sub (.pow (.lit 2) (.add WE WM)) (.lit 1)) WW)
             (.sub (.sub (.pow (.lit 2) (.div (.add WE WM) (.lit 2)))
                         (.div (.add WE WM) (.lit 2))) (.lit 1)))
       (.sub (.sub (.pow (.lit 2) (.sub (.add WE WM) (.div (.add WE WM) (.lit 2))))
                   (.sub (.add WE WM) (.div (.add WE WM) (.lit 2)))) (.lit 1))

abbrev maBody (WE WM WW BITS GS PL PB WB AZ EB EW M PASS NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "k" (.lit 0) NWM
    (Circ.call "gLaRwAtLoaded"
      [WE, WM, WW, BITS, GS, PL,
       .add PB (.mul (.mod (.add M PASS) (.lit 2)) (.sub WB PB)),
       .add PB (.mul (.mod (.add (.add M PASS) (.lit 1)) (.lit 2)) (.sub WB PB)),
       AZ, EB, EW, M, .var "k", CT,
       .mul (.add (.mul (.add (.mul (.lit 2) M) PASS) NWM) (.var "k")) TSZ,
       .add CB (.mul (.var "k") (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

theorem gMultiplyAddRwLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gMultiplyAddRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "eBase", "eWin", "m", "pass", "numWin", "numWinMul", "tSize",
                    "ctrl", "cb"]
      ∧ d.body = maBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "m") (.var "pass") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

def mulAddCliffN (weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)

def mulAddCost (weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := nwm * (7 * toffLookupAddN (weV + wmV) b g p),
    toff := nwm * toffLookupAddN (weV + wmV) b g p,
    cliff := mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB,
    meas := nwm * measLookupAddN (weV + wmV) Wv }

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE LOOP, PRICED — `cost_call_forRange_sum` AT A CELL WHOSE `tOff` MOVES.** -/
theorem gMultiplyAddRwLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p mv passv nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hmv : mE.eval eenv aenv = mv)
    (hpass : passE.eval eenv aenv = passv) (hnwm : nwmE.eval eenv aenv = nwm)
    (htsz : tszE.eval eenv aenv = tsz) (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 26) eenv
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
           cbE] m)).costN? 0 lenv aenv
      = some (mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hmv; subst hpass
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplyAddRwLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = maBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
          (.lit (passE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
          (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 24) + 2) eenv
    (Circ.call "gMultiplyAddRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
       cbE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + W6 + 24) hfind
    [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE, cbE]
    hm rfl hsub
    (fun k => laRwAtCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
      (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv)
      (((2 * mE.eval eenv aenv + passE.eval eenv aenv) * nwmE.eval eenv aenv + k)
        * tszE.eval eenv aenv) tT tB) ?cell) ?_
  case cell =>
    intro k
    have h := gLaRwAtLoaded_elab_cost (aenv := aenv)
      (("k", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
      (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
      (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
      (.add (.lit (pbE.eval eenv aenv))
        (.mul (.mod (.add (.lit (mE.eval eenv aenv)) (.lit (passE.eval eenv aenv))) (.lit 2))
          (.sub (.lit (wbE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)))))
      (.add (.lit (pbE.eval eenv aenv))
        (.mul (.mod (.add (.add (.lit (mE.eval eenv aenv)) (.lit (passE.eval eenv aenv)))
          (.lit 1)) (.lit 2))
          (.sub (.lit (wbE.eval eenv aenv)) (.lit (pbE.eval eenv aenv)))))
      (.lit (azE.eval eenv aenv)) (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv))
      (.lit (mE.eval eenv aenv)) (.var "k") (.lit (ctE.eval eenv aenv))
      (.mul (.add (.mul (.add (.mul (.lit 2) (.lit (mE.eval eenv aenv)))
        (.lit (passE.eval eenv aenv))) (.lit (nwmE.eval eenv aenv))) (.var "k"))
        (.lit (tszE.eval eenv aenv)))
      (.add (.lit (cbE.eval eenv aenv))
        (.mul (.var "k") (maStride (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
          (.lit (WE.eval eenv aenv)))))
      (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
      (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
      (gE.eval eenv aenv) (pE.eval eenv aenv)
      (((2 * mE.eval eenv aenv + passE.eval eenv aenv) * nwmE.eval eenv aenv + k)
        * tszE.eval eenv aenv)
      rfl rfl rfl rfl rfl rfl (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) hw2
    rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 24 = f + W6 + 24 from by
          rw [hW6]] at h
    exact h
  · have hn : (GExpr.lit (nwmE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = nwmE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
    rw [hn]
    simp only [Option.some_inj, mulAddCost, mulAddCliffN, laRwAtCost, Cost.mk.injEq]
    all_goals (and_intros <;> first | trivial | simp)

theorem gMultiplyAddRwLoaded_resource_is_the_parse :
    geMulAddReq.resource =
      [ (ResKey.toffoli,
         .mul (.var "numWinMul")
           (.app "toffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.t,
         .mul (.mul (.lit 7) (.var "numWinMul"))
           (.app "toffLookupAdd"
             [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"]))
      , (ResKey.clifford,
         .sum "k" (.var "numWinMul")
           (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
             (.app "cliffLookupAdd"
               [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
                .var "pieceLen",
                .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                       (.var "numWinMul")) (.var "k")) (.var "tSize")])))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas,
         .mul (.var "numWinMul")
           (.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])) ] := rfl

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE SPEC HALF — `evalF_sum_nat` WITH `cliffLookupAdd_value` AS THE CELL.**  The
`Ctx`-general statement of §20b is what lets it be spent under the `Σ`'s binder at a MOVING `tOff`;
a pinned version could not go there.  Third and last use of the technique. -/
theorem gMultiplyAddRwLoaded_R_count_parsed (dim weV wmV Wv b g p mv passv nwm tsz : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) :
    specCostOK geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB)
      (mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB) := by
  set c : Ctx := geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB with hc
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lm : ∀ f, SExpr.evalF geDefs f c (.var "m") = ((mv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lpa : ∀ f, SExpr.evalF geDefs f c (.var "pass") = ((passv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lnw : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxMA_vars]
  have lws : ∀ f, SExpr.evalF geDefs f c (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c _ _ weV wmV (lwe f) (lwm f)
  have htoff : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      = ((toffLookupAddN (weV + wmV) b g p : ℕ) : ℂ) :=
    toffLookupAdd_value 60 c _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp
  have hmeas : SExpr.evalF geDefs 64 c
      (SExpr.app "measLookupAdd" [.add (.var "wExp") (.var "wMul"), .var "W"])
      = ((measLookupAddN (weV + wmV) Wv : ℕ) : ℂ) :=
    measLookupAdd_value 60 c _ _ (weV + wmV) Wv lws lW
  have hcliff : SExpr.evalF geDefs 64 c
      (SExpr.sum "k" (.var "numWinMul")
        (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
          (.app "cliffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
             .var "pieceLen",
             .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                    (.var "numWinMul")) (.var "k")) (.var "tSize")])))
      = ((mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB : ℕ) : ℂ) := by
    refine (evalF_sum_nat geDefs 64 c "k" (.var "numWinMul") _ nwm
        (fun k => 2 * weV + 2 * wmV
          + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
        ?_ ?_).trans ?_
    · rw [lnw 64]; simp only [toN, toI_natCast, Int.toNat_natCast]
    · intro k _
      set c2 : Ctx := c.withVar "k" ((k : ℕ) : ℂ) with hc2
      -- ⚠ NONE of the ten names is `"k"`, so `withVar` leaves every lookup alone.
      have step : ∀ (v : String) (x : Nat), (("k" == v) = false) →
          (∀ f, SExpr.evalF geDefs f c (.var v) = ((x : ℕ) : ℂ)) →
          ∀ f, SExpr.evalF geDefs f c2 (.var v) = ((x : ℕ) : ℂ) := by
        intro v x hvk hv f
        rw [evalF_var_any]
        have h : c2.lookupVar v = c.lookupVar v := by
          rw [hc2]; simp [Ctx.withVar, Ctx.lookupVar, hvk]
        rw [h]
        have := hv f; rw [evalF_var_any] at this; exact this
      have mwe := step "wExp" weV rfl lwe
      have mwm := step "wMul" wmV rfl lwm
      have mW := step "W" Wv rfl lW
      have mb := step "bits" b rfl lb
      have mg := step "gSep" g rfl lg
      have mp := step "pieceLen" p rfl lp
      have mm := step "m" mv rfl lm
      have mpa := step "pass" passv rfl lpa
      have mnw := step "numWinMul" nwm rfl lnw
      have mts := step "tSize" tsz rfl lts
      have mk : ∀ f, SExpr.evalF geDefs f c2 (.var "k") = ((k : ℕ) : ℂ) := by
        intro f; rw [evalF_var_any, hc2]; simp [Ctx.withVar, Ctx.lookupVar]
      have mws : ∀ f, SExpr.evalF geDefs f c2 (.add (.var "wExp") (.var "wMul"))
          = ((weV + wmV : ℕ) : ℂ) :=
        fun f => evalF_add_nat geDefs f c2 _ _ weV wmV (mwe f) (mwm f)
      have mto : ∀ f, SExpr.evalF geDefs f c2
          (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass")) (.var "numWinMul"))
            (.var "k")) (.var "tSize"))
          = ((((2 * mv + passv) * nwm + k) * tsz : ℕ) : ℂ) := by
        intro f
        exact evalF_mul_nat geDefs f c2 _ _ ((2 * mv + passv) * nwm + k) tsz
          (evalF_add_nat geDefs f c2 _ _ ((2 * mv + passv) * nwm) k
            (evalF_mul_nat geDefs f c2 _ _ (2 * mv + passv) nwm
              (evalF_add_nat geDefs f c2 _ _ (2 * mv) passv
                (evalF_mul_nat geDefs f c2 _ _ 2 mv (evalF_lit_any geDefs f c2 2) (mm f))
                (mpa f))
              (mnw f))
            (mk f))
          (mts f)
      have marrT : ∀ j, c2.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
        intro j; rw [hc2]; show c.lookupArr "T" j = _
        rw [hc]; exact geCtxMA_lookupT dim weV wmV Wv b g p mv passv nwm tsz tT tB j
      have marrB : ∀ j, c2.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
        intro j; rw [hc2]; show c.lookupArr "Tbar" j = _
        rw [hc]; exact geCtxMA_lookupTbar dim weV wmV Wv b g p mv passv nwm tsz tT tB j
      exact evalF_add_nat geDefs 64 c2 _ _ (2 * weV + 2 * wmV)
        (cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
        (evalF_add_nat geDefs 64 c2 _ _ (2 * weV) (2 * wmV)
          (evalF_mul_nat geDefs 64 c2 _ _ 2 weV (evalF_lit_any geDefs 64 c2 2) (mwe 64))
          (evalF_mul_nat geDefs 64 c2 _ _ 2 wmV (evalF_lit_any geDefs 64 c2 2) (mwm 64)))
        (cliffLookupAdd_value 58 c2 _ _ _ _ _ _ (weV + wmV) Wv b g p
          (((2 * mv + passv) * nwm + k) * tsz) tT tB hbg mws mW mb mg mp mto marrT marrB)
    · rw [list_map_sum_range]; rfl
  intro key val hmem
  rw [gMultiplyAddRwLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := nwm * toffLookupAddN (weV + wmV) b g p)
      (evalF_mul_nat geDefs 64 c _ _ nwm (toffLookupAddN (weV + wmV) b g p) (lnw 64) htoff)
  · refine toI_of_natCast_eq (m := nwm * (7 * toffLookupAddN (weV + wmV) b g p)) ?_
    have he := evalF_mul_nat geDefs 64 c
      (.mul (.lit 7) (.var "numWinMul"))
      (SExpr.app "toffLookupAdd"
        [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep", .var "pieceLen"])
      (7 * nwm) (toffLookupAddN (weV + wmV) b g p)
      (evalF_mul_nat geDefs 64 c _ _ 7 nwm (evalF_lit_any geDefs 64 c 7) (lnw 64)) htoff
    rw [he, show 7 * nwm * toffLookupAddN (weV + wmV) b g p
          = nwm * (7 * toffLookupAddN (weV + wmV) b g p) from by ring]
  · exact toI_of_natCast_eq (m := mulAddCliffN weV wmV Wv b g p mv passv nwm tsz tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := nwm * measLookupAddN (weV + wmV) Wv)
      (evalF_mul_nat geDefs 64 c _ _ nwm (measLookupAddN (weV + wmV) Wv) (lnw 64) hmeas)

theorem gMultiplyAddRwLoaded_R_count_parsed_holds
    (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hmv : mE.eval env [("T", tT), ("Tbar", tB)] = mv)
    (hpass : passE.eval env [("T", tT), ("Tbar", tB)] = passv)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (htsz : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 26) env
        (Circ.call "gMultiplyAddRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, passE, nwE, nwmE, tszE, ctE,
           cbE] m))
      geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB) :=
  Meaning.SpecCost.intro
    (gMultiplyAddRwLoaded_elab_cost env env off weE wmE WE bE gE pE pbE wbE azE ebE ewE mE passE
      nwE nwmE tszE ctE cbE m hm tT tB rfl rfl weV wmV Wv b g p mv passv nwm tsz
      hwe hwm hW hb hg hp hmv hpass hnwm htsz hw2)
    (gMultiplyAddRwLoaded_R_count_parsed dim weV wmV Wv b g p mv passv nwm tsz tT tB hbg)

/-! ### §22a ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gMultiplyAddRwLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2,
pBase = 0, wBase = 10, addrZone = 20, eBase = 52, eWin = 0, m = 0, pass = 0, numWin = 1,
numWinMul = 4, tSize = 8, ctrl = 53, cb = 0`, `dim = 64`.  `regWidth(4,2,2) = 10`,
`pieceCount(4,2) = 2`, `zoneStride(1,1) = 8`:

* `0 < numWinMul` — `0 < 4` ✓ · `0 < wMul` ✓ · `0 < wExp` ✓ · `pass < 2` — `0 < 2` ✓;
* **`numWinMul = ceilDiv(pieceCount·pieceLen, wMul)`** — `⌈(2·2)/1⌉ = 4 = numWinMul` ✓
  ★ THIS IS THE CONJUNCT THE FIRST PROBE VIOLATED (`numWinMul = 1`);
* `pBase + regWidth ≤ wBase` — `0 + 10 ≤ 10` ✓;
* `wBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `addrZone + numWinMul·zoneStride ≤ eBase` — `20 + 4·8 = 52 ≤ 52` ✓;
* `eBase + (eWin+1)·wExp ≤ ctrl` — `52 + 1 = 53 ≤ 53` ✓;
* `ctrl < dim` — `53 < 64` ✓. -/

theorem gMultiplyAddRwLoaded_circuit_costs_fortyfour_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 90 []
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = some { t := 308, toff := 44, cliff := 308, meas := 24 } := rfl

theorem gMultiplyAddRwLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 26) []
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      geMulAddReq geDefs 64
      (geCtxMA 64 1 1 3 4 2 2 0 0 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gMultiplyAddRwLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 0 0 4 8
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 52)
    (.lit 0) (.lit 0) (.lit 0) (.lit 1) (.lit 4) (.lit 8) (.lit 53) (.lit 0) MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gMultiplyAddRwLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 0, .lit 0, .lit 0, .lit 1, .lit 4, .lit 8, .lit 53, .lit 0] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT DROPS THE PER-TRIP `2·wExp + 2·wMul` IS REFUTED.**  Inside the `Σ` the four
`copyWindowTo` calls are paid ONCE PER TRIP, so forgetting them costs `numWinMul·(2·wExp + 2·wMul)`
— which `Finset.sum_add_distrib` makes an equation `omega` can refute. -/
theorem gMultiplyAddRwLoaded_refutes_a_per_trip_copy_blind_cost
    (dim weV wmV Wv b g p mv passv nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : nwm * (2 * weV + 2 * wmV) ≠ 0) :
    ¬ specCostOK geMulAddReq geDefs 64 (geCtxMA dim weV wmV Wv b g p mv passv nwm tsz tT tB)
        { mulAddCost weV wmV Wv b g p mv passv nwm tsz tT tB with
          cliff := ∑ k ∈ Finset.range nwm,
            cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB } := by
  intro h
  have hgood := gMultiplyAddRwLoaded_R_count_parsed dim weV wmV Wv b g p mv passv nwm tsz tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.sum "k" (.var "numWinMul")
        (.add (.add (.mul (.lit 2) (.var "wExp")) (.mul (.lit 2) (.var "wMul")))
          (.app "cliffLookupAdd"
            [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits", .var "gSep",
             .var "pieceLen",
             .mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "pass"))
                    (.var "numWinMul")) (.var "k")) (.var "tSize")]))))
        ∈ geMulAddReq.resource := by
    rw [gMultiplyAddRwLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  have key : ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB)
      = nwm * (2 * weV + 2 * wmV)
        + ∑ k ∈ Finset.range nwm,
            cliffLookupAddN (weV + wmV) Wv b g p (((2 * mv + passv) * nwm + k) * tsz) tT tB := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  simp only [mulAddCost, mulAddCliffN, key] at h2
  omega

-- §22 — the Σ-fold (2026-08-25)
#print axioms gMultiplyAddRwLoaded_defines
#print axioms gMultiplyAddRwLoaded_elab_cost
#print axioms gMultiplyAddRwLoaded_resource_is_the_parse
#print axioms gMultiplyAddRwLoaded_R_count_parsed
#print axioms gMultiplyAddRwLoaded_R_count_parsed_holds
#print axioms gMultiplyAddRwLoaded_circuit_costs_fortyfour_toffoli
#print axioms gMultiplyAddRwLoaded_column_is_satisfiable
#print axioms gMultiplyAddRwLoaded_unelaborated_call_refuses_to_price
#print axioms gMultiplyAddRwLoaded_refutes_a_per_trip_copy_blind_cost

/-! ## §23 ★★★★★★ `gModExpIdealLoaded` — **THE MODULAR-EXPONENTIATION CHAIN, AND THE FIRST
    THREE-LEVEL `Σ` IN THIS LANE**

★★★ PRE-FLIGHT FIRST (owner's standing instruction).  `scripts/ProbeSpecPreflight.lean
FormalRV/Audit/GidneyEkera2021/60_GE2021.prog --only gModExpIdealLoaded --points 400` reports
**AGREES** — six admissible points (0 discarded for failing `requires`), all five constrained keys
equal at each, widths `wExp ∈ {1,…,6}`.  Only then was anything proved.

## THE SHAPE

`for 0 ≤ m < numMults: gMultiplicationRwLoaded(…, cb + m·(2·numWinMul·stride))`, and
`gMultiplicationRwLoaded` is a two-call `.seq` of §22 at `pass = 0` and `pass = 1`.  So the circuit
half is **`cost_call_forRange_sum` over `Grover.cost_seq` of two §22 instances** — no new induction,
no new loop rule.

⚠ `gMultiplicationRwLoaded` HAS NO `spec` BLOCK of its own (checked: `grep 'spec
gMultiplicationRwLoaded'` is empty).  It is a pure intermediate, so it gets a pricing lemma and a
`*_defines` pin but no column — and that is why §23's fuel has to account for its `.seq` level
explicitly rather than inheriting a proved one.

## THE FUEL, AND HOW ITS FLOOR WAS ESTABLISHED

`f + 6·(wExp+wMul) + 28` for `gMultiplicationRwLoaded` — §22's `+26`, plus ONE `elab_call_idM` peel
(`+1`) and ONE `elab_seq` level (`+1`) — and `f + 6·(wExp+wMul) + 30` for `gModExpIdealLoaded`,
which is that plus `cost_call_forRange_sum`'s `+2`.  ⚠ **NOT fitted by raising a numeral until the
answer stopped moving** (rule 2: trustworthy fuel is not an up-set): every summand is the arity of a
rule that is applied by name in the proof below, and the whole thing is a FUNCTION of the width, as
`unaryQROMSegCoh`'s `off + 6·d + 14` is.  ⚠ The handoff predicted `+29`; it is `+30`, because the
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

/-- ★ A `Σ` BINDER DOES NOT DISTURB A NAME IT DOES NOT SHADOW — stated at an ARBITRARY fuel so it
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

/-- ★ `withVar` touches `vars` ONLY, so a TABLE binding survives every `Σ` binder — `rfl`, and
    that is why the two tables are carried as one hypothesis on the outermost context. -/
theorem geArrUnder (c : Ctx) (v nm : String) (w : ℂ) (t : Nat → Nat)
    (h : ∀ j, c.lookupArr nm j = ((t j : ℕ) : ℂ)) :
    ∀ j, (c.withVar v w).lookupArr nm j = ((t j : ℕ) : ℂ) := h

/-! ### §23b THE `*_defines` PINS — `rfl` AGAINST `geGadgets`

⚠ TWO of them, and the inner one is the load-bearing one: a pin on `gModExpIdealLoaded`'s call
cannot witness `gMultiplicationRwLoaded`'s body (the `*_lookup`/callee-pin trap). -/

abbrev mrwBody (WE WM WW BITS GS PL PB WB AZ EB EW M NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.seq
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, EB, EW, M, .lit 0, NW, NWM, TSZ, CT, CB]
      (MapExpr.gen (.var "#i")))
    (Circ.call "gMultiplyAddRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, EB, EW, M, .lit 1, NW, NWM, TSZ, CT,
       .add CB (.mul NWM (maStride WE WM WW))]
      (MapExpr.gen (.var "#i")))

theorem gMultiplicationRwLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gMultiplicationRwLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "eBase", "eWin", "m", "numWin", "numWinMul", "tSize", "ctrl", "cb"]
      ∧ d.body = mrwBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "eBase") (.var "eWin") (.var "m") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-- ⚠ `m` is the LOOP BINDER here, not a parameter, so it survives `substE` as a `.var`.  It is
    passed TWICE — once as `eWin` and once as `m` — which is why the two `.var "m"`s below are not
    a transcription slip. -/
abbrev meBody (WE WM WW BITS GS PL PB WB AZ XW NM NW NWM TSZ CT CB : GExpr) : Circ :=
  Circ.forRange "m" (.lit 0) NM
    (Circ.call "gMultiplicationRwLoaded"
      [WE, WM, WW, BITS, GS, PL, PB, WB, AZ, XW, .var "m", .var "m", NW, NWM, TSZ, CT,
       .add CB (.mul (.var "m") (.mul (.mul (.lit 2) NWM) (maStride WE WM WW)))]
      (MapExpr.gen (.var "#i")))

theorem gModExpIdealLoaded_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "gModExpIdealLoaded" = some d
      ∧ d.params = ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase",
                    "addrZone", "expWire", "recBase", "numMults", "numWin", "numWinMul",
                    "tSize", "ctrl", "cb", "nA"]
      ∧ d.body = meBody (.var "wExp") (.var "wMul") (.var "W") (.var "bits") (.var "gSep")
                   (.var "pieceLen") (.var "pBase") (.var "wBase") (.var "addrZone")
                   (.var "expWire") (.var "numMults") (.var "numWin") (.var "numWinMul")
                   (.var "tSize") (.var "ctrl") (.var "cb") :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §23c THE COST WITNESSES — SPELLED TO MATCH THE THREE `laChain` `define`s -/

def toffLaChainN (weV wmV b g p nm nwm : Nat) : Nat :=
  2 * nm * nwm * toffLookupAddN (weV + wmV) b g p

def measLaChainN (weV wmV Wv nm nwm : Nat) : Nat :=
  2 * nm * nwm * measLookupAddN (weV + wmV) Wv

/-- the THREE-level `Σ` `cliffLaChain` writes, verbatim. -/
def modExpCliffN (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  ∑ m ∈ Finset.range nm, ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
    (2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * m + pp) * nwm + k) * tsz) tT tB)

/-- the two passes of ONE multiplication — §22 at `pass = 0` and `pass = 1`. -/
def mulRwCliffN (weV wmV Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat) : Nat :=
  mulAddCliffN weV wmV Wv b g p mv 0 nwm tsz tT tB
    + mulAddCliffN weV wmV Wv b g p mv 1 nwm tsz tT tB

def mulRwCost (weV wmV Wv b g p mv nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 2 * (nwm * (7 * toffLookupAddN (weV + wmV) b g p)),
    toff := 2 * (nwm * toffLookupAddN (weV + wmV) b g p),
    cliff := mulRwCliffN weV wmV Wv b g p mv nwm tsz tT tB,
    meas := 2 * (nwm * measLookupAddN (weV + wmV) Wv) }

def modExpCost (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) : Cost :=
  { t := 7 * toffLaChainN weV wmV b g p nm nwm,
    toff := toffLaChainN weV wmV b g p nm nwm,
    cliff := modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB,
    meas := measLaChainN weV wmV Wv nm nwm }

/-- ★ THE BRIDGE: the artifact's `Σ p < 2` IS the circuit's two passes.  `Finset.sum_range_succ`
    twice; stated as an EQUATION so the negative control below can be refuted by `omega`. -/
theorem modExpCliffN_as_two_passes (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) :
    modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB
      = ∑ m ∈ Finset.range nm, mulRwCliffN weV wmV Wv b g p m nwm tsz tT tB := by
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp [mulRwCliffN, mulAddCliffN, Finset.sum_range_succ]

/-! ### §23d THE PRICING LEMMAS — the `.seq` of two §22s, then the loop over it -/

set_option maxHeartbeats 1000000 in
/-- ★★★★★ **THE TWO PASSES, PRICED.**  `gMultiplicationRwLoaded` has no spec block, so this is a
pricing lemma and nothing more.  ⚠ The `t` key folds to `x + x` where `x` is the nonlinear atom
`numWinMul · (7 · toffLookupAdd …)`; `omega` sees it as an atom, which is exactly why it works. -/
theorem gMultiplicationRwLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE ebE ewE mE nwE nwmE tszE ctE cbE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p mv nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hmv : mE.eval eenv aenv = mv)
    (hnwm : nwmE.eval eenv aenv = nwm) (htsz : tszE.eval eenv aenv = tsz)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 28) eenv
        (Circ.call "gMultiplicationRwLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE,
           cbE] m)).costN? 0 lenv aenv
      = some (mulRwCost weV wmV Wv b g p mv nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hmv
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gMultiplicationRwLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE].map
        (fun e => GExpr.lit (e.eval eenv aenv))))
      = mrwBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
          (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv))
          (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 26) + 1 + 1) eenv
    (Circ.call "gMultiplicationRwLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE,
       cbE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM geGadgets aenv ((f + W6 + 26) + 1) eenv hfind
        [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, ebE, ewE, mE, nwE, nwmE, tszE, ctE, cbE] hm,
      hsub, FormalRV.QParam.elab_seq]
  have h0 := gMultiplyAddRwLoaded_elab_cost (aenv := aenv) eenv lenv f
    (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
    (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
    (.lit 0) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv)) (.lit (cbE.eval eenv aenv))
    (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv) 0 (nwmE.eval eenv aenv)
    (tszE.eval eenv aenv) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw2
  have h1 := gMultiplyAddRwLoaded_elab_cost (aenv := aenv) eenv lenv f
    (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
    (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
    (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
    (.lit (ebE.eval eenv aenv)) (.lit (ewE.eval eenv aenv)) (.lit (mE.eval eenv aenv))
    (.lit 1) (.lit (nwE.eval eenv aenv)) (.lit (nwmE.eval eenv aenv))
    (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
    (.add (.lit (cbE.eval eenv aenv))
      (.mul (.lit (nwmE.eval eenv aenv)) (maStride (.lit (weE.eval eenv aenv))
        (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv)))))
    (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
    (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
    (gE.eval eenv aenv) (pE.eval eenv aenv) (mE.eval eenv aenv) 1 (nwmE.eval eenv aenv)
    (tszE.eval eenv aenv) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hw2
  rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 26 = f + W6 + 26 from by
        rw [hW6]] at h0 h1
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq h0 h1) ?_
  simp only [Option.some_inj, mulRwCost, mulRwCliffN, mulAddCost,
    FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  -- ⚠ TWO of the five conjuncts reduce to `True` (the `cliff` and `rot` keys already match
  --   syntactically), and neither `rfl` nor `omega` proves `True` — the `trivial` branch is
  --   load-bearing, and its absence cost this proof one round trip.
  and_intros <;> first | trivial | omega

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE MODULAR-EXPONENTIATION LOOP, PRICED — `cost_call_forRange_sum` AT A CELL THAT IS
ITSELF A `.seq` OF TWO CALLS.**  The moving argument is the record base `cb + m·(2·numWinMul·stride)`
AND the window index `eWin := m`; neither is visible to a constant-cell rule. -/
theorem gModExpIdealLoaded_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (tT tB : Nat → Nat)
    (hTT : aenv.find? (fun q => q.1 == "T") = some ("T", tT))
    (hTB : aenv.find? (fun q => q.1 == "Tbar") = some ("Tbar", tB))
    (weV wmV Wv b g p nm nwm tsz : Nat)
    (hwe : weE.eval eenv aenv = weV) (hwm : wmE.eval eenv aenv = wmV)
    (hW : WE.eval eenv aenv = Wv) (hb : bE.eval eenv aenv = b) (hg : gE.eval eenv aenv = g)
    (hp : pE.eval eenv aenv = p) (hnm : nmE.eval eenv aenv = nm)
    (hnwm : nwmE.eval eenv aenv = nwm) (htsz : tszE.eval eenv aenv = tsz)
    (hw2 : 2 ≤ weV + wmV) :
    (elabAt geGadgets aenv (f + 6 * (weV + wmV) + 30) eenv
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
           naE] m)).costN? 0 lenv aenv
      = some (modExpCost weV wmV Wv b g p nm nwm tsz tT tB) := by
  subst hwe; subst hwm; subst hW; subst hb; subst hg; subst hp; subst hnm
  subst hnwm; subst htsz
  obtain ⟨d, hfind, hparams, hbody⟩ := gModExpIdealLoaded_defines
  have hsub : d.body.substE (d.params.zip
      ([weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
        naE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = meBody (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
          (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
          (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
          (.lit (xwE.eval eenv aenv)) (.lit (nmE.eval eenv aenv)) (.lit (nwE.eval eenv aenv))
          (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
          (.lit (cbE.eval eenv aenv)) := by
    rw [hparams, hbody]; rfl
  set W6 : Nat := 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) with hW6
  show (elabAt geGadgets aenv ((f + W6 + 28) + 2) eenv
    (Circ.call "gModExpIdealLoaded"
      [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
       naE] m)).costN? 0 lenv aenv = _
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_call_forRange_sum
    (genv := geGadgets) (aenv := aenv) eenv lenv (f + W6 + 28) hfind
    [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE, naE]
    hm rfl hsub
    (fun k => mulRwCost (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv)
      (bE.eval eenv aenv) (gE.eval eenv aenv) (pE.eval eenv aenv) k
      (nwmE.eval eenv aenv) (tszE.eval eenv aenv) tT tB) ?cell) ?_
  case cell =>
    intro k
    have h := gMultiplicationRwLoaded_elab_cost (aenv := aenv)
      (("m", (GExpr.lit 0).eval eenv aenv + k) :: eenv) lenv f
      (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv)) (.lit (WE.eval eenv aenv))
      (.lit (bE.eval eenv aenv)) (.lit (gE.eval eenv aenv)) (.lit (pE.eval eenv aenv))
      (.lit (pbE.eval eenv aenv)) (.lit (wbE.eval eenv aenv)) (.lit (azE.eval eenv aenv))
      (.lit (xwE.eval eenv aenv)) (.var "m") (.var "m") (.lit (nwE.eval eenv aenv))
      (.lit (nwmE.eval eenv aenv)) (.lit (tszE.eval eenv aenv)) (.lit (ctE.eval eenv aenv))
      (.add (.lit (cbE.eval eenv aenv))
        (.mul (.var "m") (.mul (.mul (.lit 2) (.lit (nwmE.eval eenv aenv)))
          (maStride (.lit (weE.eval eenv aenv)) (.lit (wmE.eval eenv aenv))
            (.lit (WE.eval eenv aenv))))))
      (MapExpr.gen (.var "#i")) rfl tT tB hTT hTB
      (weE.eval eenv aenv) (wmE.eval eenv aenv) (WE.eval eenv aenv) (bE.eval eenv aenv)
      (gE.eval eenv aenv) (pE.eval eenv aenv) k (nwmE.eval eenv aenv) (tszE.eval eenv aenv)
      rfl rfl rfl rfl rfl rfl (by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]) rfl rfl hw2
    rw [show f + 6 * (weE.eval eenv aenv + wmE.eval eenv aenv) + 28 = f + W6 + 28 from by
          rw [hW6]] at h
    exact h
  · have hn : (GExpr.lit (nmE.eval eenv aenv)).eval eenv aenv
        - (GExpr.lit 0).eval eenv aenv = nmE.eval eenv aenv := by simp [GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
    rw [hn]
    simp only [Option.some_inj, modExpCost, toffLaChainN, measLaChainN,
      modExpCliffN_as_two_passes, mulRwCost, Cost.mk.injEq]
    refine ⟨?_, ?_, trivial, ?_, ?_⟩
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    · simp
    · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-! ### §23e THE SPEC HALF — three `define`s, and the three-level `Σ` -/

theorem toffLaChain_lookup :
    geDefs.find? (fun q => q.1 == "toffLaChain")
      = some ("toffLaChain",
              { params := ["wExp", "wMul", "bits", "gSep", "pieceLen", "numMults", "numWinMul"],
                body := SExpr.mul
                          (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
                          (.app "toffLookupAdd"
                            [.add (.var "wExp") (.var "wMul"), .var "bits", .var "gSep",
                             .var "pieceLen"]) }) := rfl

theorem measLaChain_lookup :
    geDefs.find? (fun q => q.1 == "measLaChain")
      = some ("measLaChain",
              { params := ["wExp", "wMul", "W", "numMults", "numWinMul"],
                body := SExpr.mul
                          (.mul (.mul (.lit 2) (.var "numMults")) (.var "numWinMul"))
                          (.app "measLookupAdd"
                            [.add (.var "wExp") (.var "wMul"), .var "W"]) }) := rfl

theorem cliffLaChain_lookup :
    geDefs.find? (fun q => q.1 == "cliffLaChain")
      = some ("cliffLaChain",
              { params := ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "numMults",
                           "numWinMul", "tSize"],
                body := SExpr.sum "m" (.var "numMults")
                          (.sum "p" (.lit 2)
                            (.sum "k" (.var "numWinMul")
                              (.add
                                (.add (.mul (.lit 2) (.var "wExp"))
                                      (.mul (.lit 2) (.var "wMul")))
                                (.app "cliffLookupAdd"
                                  [.add (.var "wExp") (.var "wMul"), .var "W", .var "bits",
                                   .var "gSep", .var "pieceLen",
                                   .mul (.add (.mul (.add (.mul (.lit 2) (.var "m"))
                                                (.var "p")) (.var "numWinMul"))
                                          (.var "k"))
                                        (.var "tSize")]))) ) }) := rfl

theorem toffLaChain_value (F : Nat) (c : Ctx) (A B C D E G H : SExpr)
    (weV wmV b g p nm nwm : Nat) (hbg : 1 ≤ b + g)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((b : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((g : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((p : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c G = ((nm : ℕ) : ℂ))
    (hH : ∀ f, SExpr.evalF geDefs f c H = ((nwm : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 5) c (SExpr.app "toffLaChain" [A, B, C, D, E, G, H])
      = ((toffLaChainN weV wmV b g p nm nwm : ℕ) : ℂ) := by
  simp only [toffLaChainN]
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app7_unfold "toffLaChain" "wExp" "wMul" "bits" "gSep" "pieceLen" "numMults"
        "numWinMul" _ toffLaChain_lookup (F + 4) c A B C D E G H,
      hA (F + 4), hB (F + 4), hC (F + 4), hD (F + 4), hE (F + 4), hG (F + 4), hH (F + 4)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("bits", ((b : ℕ) : ℂ)) :: ("gSep", ((g : ℕ) : ℂ))
                      :: ("pieceLen", ((p : ℕ) : ℂ)) :: ("numMults", ((nm : ℕ) : ℂ))
                      :: ("numWinMul", ((nwm : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lws : ∀ f, SExpr.evalF geDefs f c1 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c1 _ _ weV wmV (lwe f) (lwm f)
  exact evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm * nwm) (toffLookupAddN (weV + wmV) b g p)
    (evalF_mul_nat geDefs (F + 4) c1 _ _ (2 * nm) nwm
      (evalF_mul_nat geDefs (F + 4) c1 _ _ 2 nm (evalF_lit_any geDefs (F + 4) c1 2) (lnm (F + 4)))
      (lnwm (F + 4)))
    (toffLookupAdd_value F c1 _ _ _ _ (weV + wmV) b g p hbg lws lb lg lp)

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

set_option maxHeartbeats 1000000 in
/-- ★★★★★★ **THE THREE-LEVEL `Σ`.**  `m < numMults`, `p < 2`, `k < numWinMul`, and the cell's
`tOff` — `((2m+p)·numWinMul + k)·tSize` — moves with ALL THREE, so the summand is a different table
SLICE at every trip.  §20b's `cliffLookupAdd_value` is stated at an ARBITRARY argument `SExpr` and
an ARBITRARY `Ctx`, which is exactly what lets it be spent three binders deep; a `Ctx`-pinned
version could not go there. -/
theorem cliffLaChain_value (F : Nat) (c : Ctx) (A B C D E G H I J : SExpr)
    (weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hA : ∀ f, SExpr.evalF geDefs f c A = ((weV : ℕ) : ℂ))
    (hB : ∀ f, SExpr.evalF geDefs f c B = ((wmV : ℕ) : ℂ))
    (hC : ∀ f, SExpr.evalF geDefs f c C = ((Wv : ℕ) : ℂ))
    (hD : ∀ f, SExpr.evalF geDefs f c D = ((b : ℕ) : ℂ))
    (hE : ∀ f, SExpr.evalF geDefs f c E = ((g : ℕ) : ℂ))
    (hG : ∀ f, SExpr.evalF geDefs f c G = ((p : ℕ) : ℂ))
    (hH : ∀ f, SExpr.evalF geDefs f c H = ((nm : ℕ) : ℂ))
    (hI : ∀ f, SExpr.evalF geDefs f c I = ((nwm : ℕ) : ℂ))
    (hJ : ∀ f, SExpr.evalF geDefs f c J = ((tsz : ℕ) : ℂ))
    (harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ))
    (harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ)) :
    SExpr.evalF geDefs (F + 7) c (SExpr.app "cliffLaChain" [A, B, C, D, E, G, H, I, J])
      = ((modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB : ℕ) : ℂ) := by
  simp only [modExpCliffN]
  rw [show F + 7 = (F + 6) + 1 from rfl,
      evalF_app9_unfold "cliffLaChain" "wExp" "wMul" "W" "bits" "gSep" "pieceLen" "numMults"
        "numWinMul" "tSize" _ cliffLaChain_lookup (F + 6) c A B C D E G H I J,
      hA (F + 6), hB (F + 6), hC (F + 6), hD (F + 6), hE (F + 6), hG (F + 6), hH (F + 6),
      hI (F + 6), hJ (F + 6)]
  set c1 : Ctx :=
    { c with vars := ("wExp", ((weV : ℕ) : ℂ)) :: ("wMul", ((wmV : ℕ) : ℂ))
                      :: ("W", ((Wv : ℕ) : ℂ)) :: ("bits", ((b : ℕ) : ℂ))
                      :: ("gSep", ((g : ℕ) : ℂ)) :: ("pieceLen", ((p : ℕ) : ℂ))
                      :: ("numMults", ((nm : ℕ) : ℂ)) :: ("numWinMul", ((nwm : ℕ) : ℂ))
                      :: ("tSize", ((tsz : ℕ) : ℂ)) :: c.vars } with hc1
  have lwe : ∀ f, SExpr.evalF geDefs f c1 (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lwm : ∀ f, SExpr.evalF geDefs f c1 (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lW : ∀ f, SExpr.evalF geDefs f c1 (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lb : ∀ f, SExpr.evalF geDefs f c1 (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lg : ∀ f, SExpr.evalF geDefs f c1 (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lp : ∀ f, SExpr.evalF geDefs f c1 (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnm : ∀ f, SExpr.evalF geDefs f c1 (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lnwm : ∀ f, SExpr.evalF geDefs f c1 (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have lts : ∀ f, SExpr.evalF geDefs f c1 (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any]; simp [hc1, Ctx.lookupVar]
  have larrT : ∀ j, c1.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrT j
  have larrB : ∀ j, c1.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc1]; exact harrB j
  refine geSumF (F + 6) c1 "m" (.var "numMults") _ nm
    (fun mm => ∑ pp ∈ Finset.range 2, ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB))
    (by rw [lnm (F + 6)]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro mm _
  set c2 : Ctx := c1.withVar "m" ((mm : ℕ) : ℂ) with hc2
  have mwe := geUnder c1 "m" "wExp" ((mm : ℕ) : ℂ) weV (by decide) lwe
  have mwm := geUnder c1 "m" "wMul" ((mm : ℕ) : ℂ) wmV (by decide) lwm
  have mW := geUnder c1 "m" "W" ((mm : ℕ) : ℂ) Wv (by decide) lW
  have mb := geUnder c1 "m" "bits" ((mm : ℕ) : ℂ) b (by decide) lb
  have mg := geUnder c1 "m" "gSep" ((mm : ℕ) : ℂ) g (by decide) lg
  have mp := geUnder c1 "m" "pieceLen" ((mm : ℕ) : ℂ) p (by decide) lp
  have mnwm := geUnder c1 "m" "numWinMul" ((mm : ℕ) : ℂ) nwm (by decide) lnwm
  have mts := geUnder c1 "m" "tSize" ((mm : ℕ) : ℂ) tsz (by decide) lts
  have mm' := geSelfV c1 "m" mm
  have marrT := geArrUnder c1 "m" "T" ((mm : ℕ) : ℂ) tT larrT
  have marrB := geArrUnder c1 "m" "Tbar" ((mm : ℕ) : ℂ) tB larrB
  refine geSumF (F + 6) c2 "p" (.lit 2) _ 2
    (fun pp => ∑ k ∈ Finset.range nwm,
      (2 * weV + 2 * wmV
        + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB))
    (by rw [evalF_lit_any]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro pp _
  set c3 : Ctx := c2.withVar "p" ((pp : ℕ) : ℂ) with hc3
  have pwe := geUnder c2 "p" "wExp" ((pp : ℕ) : ℂ) weV (by decide) mwe
  have pwm := geUnder c2 "p" "wMul" ((pp : ℕ) : ℂ) wmV (by decide) mwm
  have pW := geUnder c2 "p" "W" ((pp : ℕ) : ℂ) Wv (by decide) mW
  have pb := geUnder c2 "p" "bits" ((pp : ℕ) : ℂ) b (by decide) mb
  have pg := geUnder c2 "p" "gSep" ((pp : ℕ) : ℂ) g (by decide) mg
  have pp' := geUnder c2 "p" "pieceLen" ((pp : ℕ) : ℂ) p (by decide) mp
  have pnwm := geUnder c2 "p" "numWinMul" ((pp : ℕ) : ℂ) nwm (by decide) mnwm
  have pts := geUnder c2 "p" "tSize" ((pp : ℕ) : ℂ) tsz (by decide) mts
  have pm := geUnder c2 "p" "m" ((pp : ℕ) : ℂ) mm (by decide) mm'
  have pp2 := geSelfV c2 "p" pp
  have parrT := geArrUnder c2 "p" "T" ((pp : ℕ) : ℂ) tT marrT
  have parrB := geArrUnder c2 "p" "Tbar" ((pp : ℕ) : ℂ) tB marrB
  refine geSumF (F + 6) c3 "k" (.var "numWinMul") _ nwm
    (fun k => 2 * weV + 2 * wmV
      + cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB)
    (by rw [pnwm (F + 6)]; simp only [toN, toI_natCast, Int.toNat_natCast]) ?_
  intro k _
  set c4 : Ctx := c3.withVar "k" ((k : ℕ) : ℂ) with hc4
  have kwe := geUnder c3 "k" "wExp" ((k : ℕ) : ℂ) weV (by decide) pwe
  have kwm := geUnder c3 "k" "wMul" ((k : ℕ) : ℂ) wmV (by decide) pwm
  have kW := geUnder c3 "k" "W" ((k : ℕ) : ℂ) Wv (by decide) pW
  have kb := geUnder c3 "k" "bits" ((k : ℕ) : ℂ) b (by decide) pb
  have kg := geUnder c3 "k" "gSep" ((k : ℕ) : ℂ) g (by decide) pg
  have kp := geUnder c3 "k" "pieceLen" ((k : ℕ) : ℂ) p (by decide) pp'
  have knwm := geUnder c3 "k" "numWinMul" ((k : ℕ) : ℂ) nwm (by decide) pnwm
  have kts := geUnder c3 "k" "tSize" ((k : ℕ) : ℂ) tsz (by decide) pts
  have km := geUnder c3 "k" "m" ((k : ℕ) : ℂ) mm (by decide) pm
  have kpp := geUnder c3 "k" "p" ((k : ℕ) : ℂ) pp (by decide) pp2
  have kk := geSelfV c3 "k" k
  have karrT := geArrUnder c3 "k" "T" ((k : ℕ) : ℂ) tT parrT
  have karrB := geArrUnder c3 "k" "Tbar" ((k : ℕ) : ℂ) tB parrB
  have kws : ∀ f, SExpr.evalF geDefs f c4 (.add (.var "wExp") (.var "wMul"))
      = ((weV + wmV : ℕ) : ℂ) := fun f => evalF_add_nat geDefs f c4 _ _ weV wmV (kwe f) (kwm f)
  have kto : ∀ f, SExpr.evalF geDefs f c4
      (.mul (.add (.mul (.add (.mul (.lit 2) (.var "m")) (.var "p")) (.var "numWinMul"))
        (.var "k")) (.var "tSize"))
      = ((((2 * mm + pp) * nwm + k) * tsz : ℕ) : ℂ) := by
    intro f
    exact evalF_mul_nat geDefs f c4 _ _ ((2 * mm + pp) * nwm + k) tsz
      (evalF_add_nat geDefs f c4 _ _ ((2 * mm + pp) * nwm) k
        (evalF_mul_nat geDefs f c4 _ _ (2 * mm + pp) nwm
          (evalF_add_nat geDefs f c4 _ _ (2 * mm) pp
            (evalF_mul_nat geDefs f c4 _ _ 2 mm (evalF_lit_any geDefs f c4 2) (km f))
            (kpp f))
          (knwm f))
        (kk f))
      (kts f)
  exact evalF_add_nat geDefs (F + 6) c4 _ _ (2 * weV + 2 * wmV)
    (cliffLookupAddN (weV + wmV) Wv b g p (((2 * mm + pp) * nwm + k) * tsz) tT tB)
    (evalF_add_nat geDefs (F + 6) c4 _ _ (2 * weV) (2 * wmV)
      (evalF_mul_nat geDefs (F + 6) c4 _ _ 2 weV (evalF_lit_any geDefs (F + 6) c4 2) (kwe (F + 6)))
      (evalF_mul_nat geDefs (F + 6) c4 _ _ 2 wmV (evalF_lit_any geDefs (F + 6) c4 2)
        (kwm (F + 6))))
    (cliffLookupAdd_value F c4 _ _ _ _ _ _ (weV + wmV) Wv b g p
      (((2 * mm + pp) * nwm + k) * tsz) tT tB hbg kws kW kb kg kp kto karrT karrB)

/-! ### §23f THE CONTEXT, THE PARSE PIN AND THE COLUMN -/

/-- ⚠ NINE names AND **TWO** tables.  `ctxOf` alone would read the whole `cliffLaChain` `Σ` as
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

set_option maxHeartbeats 1000000 in
theorem gModExpIdealLoaded_R_count_parsed (dim weV wmV Wv b g p nm nwm tsz : Nat)
    (tT tB : Nat → Nat) (hbg : 1 ≤ b + g) :
    specCostOK geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB)
      (modExpCost weV wmV Wv b g p nm nwm tsz tT tB) := by
  set c : Ctx := geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB with hc
  have lwe : ∀ f, SExpr.evalF geDefs f c (.var "wExp") = ((weV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lwm : ∀ f, SExpr.evalF geDefs f c (.var "wMul") = ((wmV : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lW : ∀ f, SExpr.evalF geDefs f c (.var "W") = ((Wv : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lb : ∀ f, SExpr.evalF geDefs f c (.var "bits") = ((b : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lg : ∀ f, SExpr.evalF geDefs f c (.var "gSep") = ((g : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lp : ∀ f, SExpr.evalF geDefs f c (.var "pieceLen") = ((p : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lnm : ∀ f, SExpr.evalF geDefs f c (.var "numMults") = ((nm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lnwm : ∀ f, SExpr.evalF geDefs f c (.var "numWinMul") = ((nwm : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have lts : ∀ f, SExpr.evalF geDefs f c (.var "tSize") = ((tsz : ℕ) : ℂ) := by
    intro f; rw [evalF_var_any, hc]; simp [Ctx.lookupVar, geCtxME_vars]
  have harrT : ∀ j, c.lookupArr "T" j = ((tT j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxME_lookupT dim weV wmV Wv b g p nm nwm tsz tT tB j
  have harrB : ∀ j, c.lookupArr "Tbar" j = ((tB j : ℕ) : ℂ) := by
    intro j; rw [hc]; exact geCtxME_lookupTbar dim weV wmV Wv b g p nm nwm tsz tT tB j
  have htoff : SExpr.evalF geDefs 64 c
      (SExpr.app "toffLaChain"
        [.var "wExp", .var "wMul", .var "bits", .var "gSep", .var "pieceLen", .var "numMults",
         .var "numWinMul"])
      = ((toffLaChainN weV wmV b g p nm nwm : ℕ) : ℂ) :=
    toffLaChain_value 59 c _ _ _ _ _ _ _ weV wmV b g p nm nwm hbg lwe lwm lb lg lp lnm lnwm
  have hmeas : SExpr.evalF geDefs 64 c
      (SExpr.app "measLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "numMults", .var "numWinMul"])
      = ((measLaChainN weV wmV Wv nm nwm : ℕ) : ℂ) :=
    measLaChain_value 59 c _ _ _ _ _ weV wmV Wv nm nwm lwe lwm lW lnm lnwm
  have hcliff : SExpr.evalF geDefs 64 c
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"])
      = ((modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB : ℕ) : ℂ) :=
    cliffLaChain_value 57 c _ _ _ _ _ _ _ _ _ weV wmV Wv b g p nm nwm tsz tT tB hbg
      lwe lwm lW lb lg lp lnm lnwm lts harrT harrB
  intro key val hmem
  rw [gModExpIdealLoaded_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := toffLaChainN weV wmV b g p nm nwm) htoff
  · exact toI_of_natCast_eq (m := 7 * toffLaChainN weV wmV b g p nm nwm)
      (evalF_mul_nat geDefs 64 c _ _ 7 (toffLaChainN weV wmV b g p nm nwm)
        (evalF_lit_any geDefs 64 c 7) htoff)
  · exact toI_of_natCast_eq (m := modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB) hcliff
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := measLaChainN weV wmV Wv nm nwm) hmeas

theorem gModExpIdealLoaded_R_count_parsed_holds
    (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat)
    (hbg : 1 ≤ b + g) (hw2 : 2 ≤ weV + wmV) (env : VarEnv) (off : Nat)
    (weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE nwmE tszE ctE cbE naE : GExpr)
    (m : MapExpr) (hm : m.isId = true)
    (hwe : weE.eval env [("T", tT), ("Tbar", tB)] = weV)
    (hwm : wmE.eval env [("T", tT), ("Tbar", tB)] = wmV)
    (hW : WE.eval env [("T", tT), ("Tbar", tB)] = Wv)
    (hb : bE.eval env [("T", tT), ("Tbar", tB)] = b)
    (hg : gE.eval env [("T", tT), ("Tbar", tB)] = g)
    (hp : pE.eval env [("T", tT), ("Tbar", tB)] = p)
    (hnm : nmE.eval env [("T", tT), ("Tbar", tB)] = nm)
    (hnwm : nwmE.eval env [("T", tT), ("Tbar", tB)] = nwm)
    (htsz : tszE.eval env [("T", tT), ("Tbar", tB)] = tsz) :
    SpecCost env [("T", tT), ("Tbar", tB)]
      (elabAt geGadgets [("T", tT), ("Tbar", tB)] (off + 6 * (weV + wmV) + 30) env
        (Circ.call "gModExpIdealLoaded"
          [weE, wmE, WE, bE, gE, pE, pbE, wbE, azE, xwE, rbE, nmE, nwE, nwmE, tszE, ctE, cbE,
           naE] m))
      geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB) :=
  Meaning.SpecCost.intro
    (gModExpIdealLoaded_elab_cost env env off weE wmE WE bE gE pE pbE wbE azE xwE rbE nmE nwE
      nwmE tszE ctE cbE naE m hm tT tB rfl rfl weV wmV Wv b g p nm nwm tsz
      hwe hwm hW hb hg hp hnm hnwm htsz hw2)
    (gModExpIdealLoaded_R_count_parsed dim weV wmV Wv b g p nm nwm tsz tT tB hbg)

/-! ### §23g ⚠ ANTI-VACUITY — EVERY `requires` CONJUNCT CHECKED NUMERICALLY

`gModExpIdealLoaded` at `wExp = 1, wMul = 1, W = 3, bits = 4, gSep = 2, pieceLen = 2, pBase = 0,
wBase = 10, addrZone = 20, expWire = 52, recBase = 53, numMults = 1, numWin = 1, numWinMul = 4,
tSize = 8, ctrl = 54, cb = 0, nA = 1`, `dim = 64`.  `regWidth(4,2,2) = 10`, `pieceCount(4,2) = 2`,
`zoneStride(1,1) = 2·2 + 2¹ + 2¹ = 8`:

* `0 < numMults` — `0 < 1` ✓ · `0 < numWinMul` — `0 < 4` ✓ · `0 < wExp` ✓ · `0 < wMul` ✓;
* **`numWinMul = ceilDiv(pieceCount(bits,gSep)·pieceLen, wMul)`** — `⌈(2·2)/1⌉ = 4` ✓
  ★ the conjunct an earlier probe violated by measuring at `numWinMul = 1`;
* `pBase + regWidth ≤ wBase` — `0 + 10 ≤ 10` ✓;
* `wBase + regWidth ≤ addrZone` — `10 + 10 ≤ 20` ✓;
* `addrZone + numWinMul·zoneStride ≤ expWire` — `20 + 4·8 = 52 ≤ 52` ✓;
* `expWire + numMults·wExp ≤ ctrl` — `52 + 1 = 53 ≤ 54` ✓;
* `ctrl < dim` — `54 < 64` ✓.

★ The cost is NONZERO on FOUR keys, and is EXACTLY twice §22's `{t := 308, toff := 44,
cliff := 308, meas := 24}` — one multiplication is two passes of the Σ-fold. -/

theorem gModExpIdealLoaded_circuit_costs_eightyeight_toffoli :
    Circ.cost? [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 100 []
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = some { t := 616, toff := 88, cliff := 616, meas := 48 } := rfl

theorem gModExpIdealLoaded_column_is_satisfiable :
    SpecCost [] [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
        (0 + 6 * (1 + 1) + 30) []
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      geModExpReq geDefs 64
      (geCtxME 64 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8)) :=
  gModExpIdealLoaded_R_count_parsed_holds 64 1 1 3 4 2 2 1 4 8
    (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) (by omega) (by omega) [] 0
    (.lit 1) (.lit 1) (.lit 3) (.lit 4) (.lit 2) (.lit 2) (.lit 0) (.lit 10) (.lit 20) (.lit 52)
    (.lit 53) (.lit 1) (.lit 1) (.lit 4) (.lit 8) (.lit 54) (.lit 0) (.lit 1) MapExpr.idM rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### §23h ⚠⚠ THE NEGATIVE CONTROLS -/

theorem gModExpIdealLoaded_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)]
      (elabAt geGadgets [("T", fun j => (7 * j + 3) % 8), ("Tbar", fun j => (5 * j + 1) % 8)] 0 env
        (Circ.call "gModExpIdealLoaded"
          [.lit 1, .lit 1, .lit 3, .lit 4, .lit 2, .lit 2, .lit 0, .lit 10, .lit 20, .lit 52,
           .lit 53, .lit 1, .lit 1, .lit 4, .lit 8, .lit 54, .lit 0, .lit 1] MapExpr.idM))
      = none := rfl

/-- ⚠⚠ **A COST THAT BILLS ONE PASS PER MULTIPLICATION INSTEAD OF TWO IS REFUTED.**  The `Σ p < 2`
is the `.seq` of `gMultiplicationRwLoaded`; dropping the `pass = 1` half loses
`∑ m < numMults . mulAddCliff(m, 1)`.  ⚠ Stated as an EQUATION (`Finset.sum_add_distrib` inside
`modExpCliffN_as_two_passes`), not as a bound — the unsound-negative-control trap. -/
theorem gModExpIdealLoaded_refutes_a_single_pass_cost
    (dim weV wmV Wv b g p nm nwm tsz : Nat) (tT tB : Nat → Nat) (hbg : 1 ≤ b + g)
    (hnz : ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 1 nwm tsz tT tB ≠ 0) :
    ¬ specCostOK geModExpReq geDefs 64 (geCtxME dim weV wmV Wv b g p nm nwm tsz tT tB)
        { modExpCost weV wmV Wv b g p nm nwm tsz tT tB with
          cliff := ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 0 nwm tsz tT tB } := by
  intro h
  have hgood := gModExpIdealLoaded_R_count_parsed dim weV wmV Wv b g p nm nwm tsz tT tB hbg
  have hmem : (ResKey.clifford,
      (SExpr.app "cliffLaChain"
        [.var "wExp", .var "wMul", .var "W", .var "bits", .var "gSep", .var "pieceLen",
         .var "numMults", .var "numWinMul", .var "tSize"]))
        ∈ geModExpReq.resource := by
    rw [gModExpIdealLoaded_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  have key : modExpCliffN weV wmV Wv b g p nm nwm tsz tT tB
      = (∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 0 nwm tsz tT tB)
        + ∑ m ∈ Finset.range nm, mulAddCliffN weV wmV Wv b g p m 1 nwm tsz tT tB := by
    rw [modExpCliffN_as_two_passes]
    simp only [mulRwCliffN]
    rw [Finset.sum_add_distrib]
  simp only [modExpCost, key] at h2
  omega

/-- ⚠ …and the TABLE is load-bearing on this column too: the two `Σ`s over `T`/`Tbar` are inside
`cliffLookupAdd`, so a different table is a different Clifford count. -/
theorem gModExpIdealLoaded_sees_the_table :
    modExpCliffN 1 1 3 4 2 2 1 4 8 (fun j => (7 * j + 3) % 8) (fun j => (5 * j + 1) % 8) = 616
      ∧ modExpCliffN 1 1 3 4 2 2 1 4 8 (fun _ => 0) (fun _ => 0) = 440 := ⟨by decide, by decide⟩

-- §23 — the modular-exponentiation chain (2026-08-25)
#print axioms evalF_app7_unfold
#print axioms evalF_app9_unfold
#print axioms gMultiplicationRwLoaded_defines
#print axioms gModExpIdealLoaded_defines
#print axioms gMultiplicationRwLoaded_elab_cost
#print axioms gModExpIdealLoaded_elab_cost
#print axioms toffLaChain_value
#print axioms measLaChain_value
#print axioms cliffLaChain_value
#print axioms gModExpIdealLoaded_resource_is_the_parse
#print axioms gModExpIdealLoaded_R_count_parsed
#print axioms gModExpIdealLoaded_R_count_parsed_holds
#print axioms gModExpIdealLoaded_circuit_costs_eightyeight_toffoli
#print axioms gModExpIdealLoaded_column_is_satisfiable
#print axioms gModExpIdealLoaded_unelaborated_call_refuses_to_price
#print axioms gModExpIdealLoaded_refutes_a_single_pass_cost
#print axioms gModExpIdealLoaded_sees_the_table

end FormalRV.Audit.GidneyEkera2021.ResourceProof

-- reparse-2026-08-29
