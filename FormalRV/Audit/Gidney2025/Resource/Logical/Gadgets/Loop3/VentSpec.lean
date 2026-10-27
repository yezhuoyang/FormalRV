import FormalRV.Audit.Gidney2025.Resource.Logical.Gadgets.Loop3.VentLedger

/-!
# Gidney2025 resource proof: the vent spec ledger and `gLoop4Step`

The `define`s the `resource` block of `gLoop4Step` names, each as a value lemma at an arbitrary
argument `SExpr` and an arbitrary `Ctx`, so that they can be spent under a `Σ`: the `define` pins
against `gDefs`, the two binder facts (`lookupVar_withVar_of_ne`, `lookupVar_withVar_self`), the
four leaves (`cliffCmp_app_value`, `cliffPPTotal_app_value`, `toffVent_app_value`,
`czParity_app_value`), `cliffVent_app_value` and the step tallies (`toffL4Step_app_value`,
`measL4Step_app_value`, `cliffL4Step_app_value`); the context with two array channels
(`gCtxL4S`); the controls; and the `gLoop4Step` column welded
(`gLoop4Step_R_count_parsed_holds`).
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace FormalRV.Audit.Gidney2025.ResourceProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam (elabAt)

/-! ## §26 THE VENT **SPEC** LEDGER — SEVEN VALUE LEMMAS, EVERY ONE `Ctx`-GENERAL

§25 built the CIRCUIT half of `gLoop4Step`.  This section builds the other half's vocabulary: the
`define`s its `resource` block names, each as a value lemma **at an arbitrary argument `SExpr` and
an arbitrary `Ctx`**.

**THE GENERALITY IS THE POINT, AND THIS CAMPAIGN HAS PAID FOR LEARNING IT FOUR TIMES.**
§19b re-derived §12's and §13's `Ctx`-pinned lemmas; §20a re-derived §15's and §11's.  A lemma
stated at ONE context cannot be spent under a binder, and

    cliffL4(wW, WF, fW, tr, tOff) = Σ j < WF . cliffL4Step(wW, fW, tr, tOff + j*2*2^wW)

binds `cliffL4Step` under a `Σ` immediately — as does `cliffU3`'s DOUBLE `Σ`.  §20b's lemmas were
general the first time and GE2021's three-level `Σ m . Σ p . Σ k` then needed **zero** new value
lemmas.  Everything below takes `(F : Nat) (c : Ctx)` and arbitrary argument expressions.

NOTHING HERE IS A NEW RULE.  Seven lemmas, all closed by rules that predate this section:
`evalF_app_any` · `evalF_app_sum_nat` · `evalF_sum_nat` · `sum_map_range_eq_finset_sum` ·
`evalF_{add,mul,sub,pow,fdiv}_nat` · `gPopCountBelow_app_value` · `toffLk_app_value` ·
`cliffLk_app_value` · `cliffAdd_app_value` · `cliffBack_app_value`. -/

/-! ### §26a THE `define` PINS — `rfl` AGAINST `gDefs`

EVERY `SExpr` BELOW WAS READ OFF THE PARSE with `scripts/ProbeG25VentDefs.lean` (`repr` dump)
before it was written down.  A hand-transcribed nested term that merely looks right does not close
by `rfl`, and a `_lookup` that fails is the cheapest possible failure. -/

theorem gCliffCmp_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffCmp") = some ("cliffCmp", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.sub (SExpr.mul (.lit 11) (.var "n")) (.lit 3) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffVent") = some ("toffVent", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.add
          (SExpr.app "toffLk" [SExpr.fdiv (.var "n") (.lit 2)])
          (SExpr.app "toffLk" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCzParity_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "czParity") = some ("czParity", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.mul (SExpr.pow (.lit 2) (SExpr.fdiv (.var "n") (.lit 2)))
          (SExpr.pow (.lit 2) (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gCliffVent_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffVent") = some ("cliffVent", d)
      ∧ d.params = ["n"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.app "cliffPPTotal" [SExpr.fdiv (.var "n") (.lit 2)])
            (SExpr.app "cliffPPTotal" [SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))]))
          (SExpr.mul (.lit 3) (SExpr.app "czParity" [.var "n"])) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gToffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "toffL4Step") = some ("toffL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 3) (.var "fW")))
            (.lit 1))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

theorem gMeasL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "measL4Step") = some ("measL4Step", d)
      ∧ d.params = ["wW", "fW"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.mul (.lit 2) (SExpr.app "toffLk" [.var "wW"]))
              (SExpr.mul (.lit 5) (.var "fW")))
            (.lit 4))
          (SExpr.app "toffVent" [.var "wW"]) :=
  ⟨_, rfl, rfl, rfl⟩

/-- TEN LEFT-ASSOCIATED SUMMANDS.  The `resource` line reads left to right and the parser
    associates left, so the term below is `((((((((a+b)+c)+d)+e)+f)+g)+h)+i)+j` — nine `.add`s,
    which is exactly the nine nested `evalF_add_nat`s the value lemma spends. -/
theorem gCliffL4Step_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "cliffL4Step") = some ("cliffL4Step", d)
      ∧ d.params = ["wW", "fW", "tr", "tOff"]
      ∧ d.body = SExpr.add
          (SExpr.add
            (SExpr.add
              (SExpr.add
                (SExpr.add
                  (SExpr.add
                    (SExpr.add
                      (SExpr.add
                        (SExpr.add
                          (SExpr.mul (.lit 2) (.var "wW"))
                          (SExpr.app "cliffLk"
                            [.var "wW", SExpr.add (.var "fW") (.lit 1), .var "tOff"]))
                        (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]))
                      (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
                    (SExpr.app "cliffBack" [.var "fW", .var "tr"]))
                  (SExpr.app "cliffLk"
                    [.var "wW", SExpr.add (.var "fW") (.lit 1),
                     SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))]))
                (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]))
              (SExpr.mul (.lit 2) (SExpr.add (.var "fW") (.lit 1))))
            (SExpr.app "cliffVent" [.var "wW"]))
          (SExpr.mul (.lit 3) (SExpr.app "czParity" [.var "wW"])) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §26b THE TWO BINDER FACTS, EXTRACTED ONCE

`czVent`'s body is a `Σ b . Σ mL . …`, so its cell is read under TWO prepended bindings and every
name the cell mentions (`n`, `tOff`, and `b` itself, from inside `mL`) has to be looked up PAST
them.  §12b's `gPopCountBelow_app_value` inlines this as a local `hshadow`; a double `Σ` needs it
four times, so it is a lemma here. -/

theorem lookupVar_withVar_of_ne (c : Ctx) (v s : String) (z w : ℂ)
    (hne : (v == s) = false) (hz : c.lookupVar s = z) :
    (c.withVar v w).lookupVar s = z := by
  simp only [Ctx.withVar, Ctx.lookupVar, List.find?_cons, hne]
  exact hz

theorem lookupVar_withVar_self (c : Ctx) (v : String) (w : ℂ) :
    (c.withVar v w).lookupVar v = w := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-! ### §26c THE FOUR LEAVES — `cliffCmp`, `cliffPPTotal`, `toffVent`, `czVent` -/

/-- `cliffCmp(n) = 11·n − 3`, at an arbitrary argument and an arbitrary `Ctx`.
    THE ℕ-MONUS IS A HYPOTHESIS, NOT A HOPE: `evalF` subtracts in ℂ and ℕ truncates at zero, so
    `3 ≤ 11·n` is load-bearing exactly as `cliffAdd_app_value`'s `15 ≤ 14·n` is.  Both call sites
    (`cliffL4Step`, `cliffU3Step`) spell the argument `fW+1` / `ellW+1` with `1 ≤ f` in the block's
    own `requires`, so it discharges by `omega`. -/
theorem cliffCmp_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) (h3 : 3 ≤ 11 * nv) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffCmp" [nE]) = ((11 * nv - 3 : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffCmp_lookup
  rw [evalF_app_any gDefs F c "cliffCmp" "cliffCmp" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  exact evalF_sub_nat gDefs F c1 _ _ _ 3 h3
    (evalF_mul_nat gDefs F c1 _ _ 11 _ (evalF_lit_any _ _ _ _) (by rw [evalF_var_any, hn1]))
    (evalF_lit_any _ _ _ _)

/-- `cliffPPTotal(k)`, **STANDALONE**.  §20g proves this expression only INSIDE `cliffLk`'s
    callee context, where the argument is fixed to `.var "a"`; `cliffVent` needs it at TWO different
    arguments (`n // 2` and `n − n // 2`) in the SAME context, so the inlined version cannot be
    spent and this lemma is a real addition, not a copy. -/
theorem cliffPPTotal_app_value (F : Nat) (c : Ctx) (kE : SExpr) (kv : Nat)
    (hk : SExpr.evalF gDefs F c kE = ((kv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "cliffPPTotal" [kE])
      = ((cliffPPTotalN kv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffPPTotal_lookup
  have h1 : kv < 2 ^ kv := pp_lt_two_pow kv
  rw [evalF_app_any gDefs F c "cliffPPTotal" "cliffPPTotal" [kE] d hfind, hparams, hbody,
      cliffPPTotalN]
  set c1 : Ctx := { c with
      vars := (["k"].zip ([kE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hk1 : c1.lookupVar "k" = ((kv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hk]
  exact evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1) + 2 * kv) 2
    (evalF_add_nat gDefs F c1 _ _ (5 * (2 ^ kv - kv - 1)) (2 * kv)
      (evalF_mul_nat gDefs F c1 _ _ 5 (2 ^ kv - kv - 1) (evalF_lit_any _ _ _ _)
        (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv - kv) 1 (by omega)
          (evalF_sub_nat gDefs F c1 _ _ (2 ^ kv) kv (by omega)
            (evalF_pow_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
              (by rw [evalF_var_any, hk1]))
            (by rw [evalF_var_any, hk1]))
          (evalF_lit_any _ _ _ _)))
      (evalF_mul_nat gDefs F c1 _ _ 2 kv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hk1])))
    (evalF_lit_any _ _ _ _)

/-- `toffVent(n) = toffLk(n // 2) + toffLk(n − n // 2)`, at an arbitrary argument and `Ctx`.

**`//` PARSES TO `SExpr.fdiv`, AND `evalF_fdiv_nat` FLOORS.**  That is why this lemma is SOUND
AT ODD WIDTHS in a way a `/`-written line would not be: at `n = 5` the two half-brackets are
`toffLk(2)` and `toffLk(3)`, not two copies of `toffLk(2.5)` rounded some other way, and the ℕ
answer `n − n/2` is the honest complement of `n/2` for every `n`.  The `n / 2 ≤ n` side condition
of the `sub` is `Nat.div_le_self`, which holds unconditionally — so this lemma carries **no width
hypothesis at all**.  `2 ≤ w4` is needed by the CIRCUIT half; the spec half does not want it. -/
theorem toffVent_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs (F + 1) c nE = ((nv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 2) c (SExpr.app "toffVent" [nE]) = ((toffVentN nv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffVent_lookup
  rw [show F + 2 = (F + 1) + 1 from rfl,
      evalF_app_any gDefs (F + 1) c "toffVent" "toffVent" [nE] d hfind, hparams, hbody,
      toffVentN]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs (F + 1) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hlo : SExpr.evalF gDefs F c1 (SExpr.fdiv (.var "n") (.lit 2)) = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs F c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs F c1 (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2)))
      = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs F c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 1) c1 _ _ (2 ^ (nv / 2) - nv / 2 - 1)
    (2 ^ (nv - nv / 2) - (nv - nv / 2) - 1)
    (toffLk_app_value F c1 _ (nv / 2) hlo)
    (toffLk_app_value F c1 _ (nv - nv / 2) hhi)

/-- `czParity(n) = 2^(n//2) · 2^(n − n//2)`: the cells of one record-parity grid (2026-10-09),
    each one guarded `CZ`.  It reads no table: the grid guards every cell by a record parity, so its
    count does not depend on `Tbar` (the per-bit vent's `czVent` did). -/
theorem czParity_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs F c nE = ((nv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 1) c (SExpr.app "czParity" [nE])
      = ((2 ^ (nv / 2) * 2 ^ (nv - nv / 2) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCzParity_lookup
  rw [evalF_app_any gDefs F c "czParity" "czParity" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with
      vars := (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs F c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hlo : SExpr.evalF gDefs F c1 (SExpr.fdiv (.var "n") (.lit 2)) = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs F c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  exact evalF_mul_nat gDefs F c1 _ _ (2 ^ (nv / 2)) (2 ^ (nv - nv / 2))
    (evalF_pow_nat gDefs F c1 _ _ 2 (nv / 2) (evalF_lit_any _ _ _ _) hlo)
    (evalF_pow_nat gDefs F c1 _ _ 2 (nv - nv / 2) (evalF_lit_any _ _ _ _)
      (evalF_sub_nat gDefs F c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
        (by rw [evalF_var_any, hn1]) hlo))

/-! ### §26d `cliffVent`, THE TWO STEP TALLIES, AND `cliffL4Step` -/

/-- `cliffVent(n) = cliffPPTotal(n//2) + cliffPPTotal(n − n//2) + 3·czParity(n)`: the two
    power-product brackets and one record-parity grid, three Cliffords a `CZ` (§25, measured). -/
theorem cliffVent_app_value (F : Nat) (c : Ctx) (nE : SExpr) (nv : Nat)
    (hn : SExpr.evalF gDefs (F + 3) c nE = ((nv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 4) c (SExpr.app "cliffVent" [nE])
      = ((cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2)
            + 3 * (2 ^ (nv / 2) * 2 ^ (nv - nv / 2)) : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffVent_lookup
  rw [show F + 4 = (F + 3) + 1 from rfl,
      evalF_app_any gDefs (F + 3) c "cliffVent" "cliffVent" [nE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["n"].zip ([nE].map (fun a => SExpr.evalF gDefs (F + 3) c a))) ++ c.vars } with hc1
  have hn1 : c1.lookupVar "n" = ((nv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hn]
  have hlo : SExpr.evalF gDefs (F + 2) c1 (SExpr.fdiv (.var "n") (.lit 2))
      = ((nv / 2 : ℕ) : ℂ) :=
    evalF_fdiv_nat gDefs (F + 2) c1 _ _ nv 2 (by rw [evalF_var_any, hn1]) (evalF_lit_any _ _ _ _)
  have hhi : SExpr.evalF gDefs (F + 2) c1
      (SExpr.sub (.var "n") (SExpr.fdiv (.var "n") (.lit 2))) = ((nv - nv / 2 : ℕ) : ℂ) :=
    evalF_sub_nat gDefs (F + 2) c1 _ _ nv (nv / 2) (Nat.div_le_self nv 2)
      (by rw [evalF_var_any, hn1]) hlo
  exact evalF_add_nat gDefs (F + 3) c1 _ _
    (cliffPPTotalN (nv / 2) + cliffPPTotalN (nv - nv / 2))
    (3 * (2 ^ (nv / 2) * 2 ^ (nv - nv / 2)))
    (evalF_add_nat gDefs (F + 3) c1 _ _ (cliffPPTotalN (nv / 2))
      (cliffPPTotalN (nv - nv / 2))
      (cliffPPTotal_app_value (F + 2) c1 _ (nv / 2) hlo)
      (cliffPPTotal_app_value (F + 2) c1 _ (nv - nv / 2) hhi))
    (evalF_mul_nat gDefs (F + 3) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czParity_app_value (F + 2) c1 _ nv (by rw [evalF_var_any, hn1])))

/-- `toffL4Step(wW, fW) = 2·toffLk(wW) + 3·fW + 1 + toffVent(wW)`, at arbitrary arguments.
    Stated at a fully general `fW` — `gLoop4Step` instantiates it at `e+1`, but `toffL4`'s
    `WF·toffL4Step(wW, fW)` wants it with `fW` left alone. -/
theorem toffL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "toffL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 3 * fv + 1 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gToffL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "toffL4Step" "toffL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv + 1) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 3 * fv) 1
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (3 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 3 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

/-- `measL4Step(wW, fW) = 2·toffLk(wW) + 5·fW + 4 + toffVent(wW)`.  SAME `toffVent` TERM as
    the Toffoli line: a lookup's measurement count equals its Toffoli count, and the vent's two
    half-brackets are measured exactly as often as they are opened.  The lines differ ONLY in
    `3·fW + 1` vs `5·fW + 4` — the `+3 fW` and `+3` of the extra `H`/`measure`/`when` spine. -/
theorem measL4Step_app_value (F : Nat) (c : Ctx) (wE fE : SExpr) (wv fv : Nat)
    (hw : SExpr.evalF gDefs (F + 2) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 2) c fE = ((fv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 3) c (SExpr.app "measL4Step" [wE, fE])
      = ((2 * (2 ^ wv - wv - 1) + 5 * fv + 4 + toffVentN wv : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gMeasL4Step_lookup
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app_any gDefs (F + 2) c "measL4Step" "measL4Step" [wE, fE] d hfind, hparams, hbody]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW"].zip ([wE, fE].map (fun a => SExpr.evalF gDefs (F + 2) c a))) ++ c.vars }
    with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = ((fv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  exact evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv + 4) (toffVentN wv)
    (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1) + 5 * fv) 4
      (evalF_add_nat gDefs (F + 2) c1 _ _ (2 * (2 ^ wv - wv - 1)) (5 * fv)
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 2 (2 ^ wv - wv - 1) (evalF_lit_any _ _ _ _)
          (toffLk_app_value (F + 1) c1 _ wv (by rw [evalF_var_any, hw1])))
        (evalF_mul_nat gDefs (F + 2) c1 _ _ 5 fv (evalF_lit_any _ _ _ _)
          (by rw [evalF_var_any, hf1])))
      (evalF_lit_any _ _ _ _))
    (toffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1]))

-- `set_option … in` GOES BEFORE THE DOCSTRING, NOT BETWEEN IT AND THE `theorem` — Lean reports
-- the latter as `unexpected token 'set_option'; expected 'lemma'`, which names neither.
set_option maxHeartbeats 1000000 in
/-- **`cliffL4Step(wW, fW, tr, tOff)` — TEN SUMMANDS, NINE NESTED `evalF_add_nat`s, AT AN
    ARBITRARY `Ctx` AND ARBITRARY ARGUMENT `SExpr`s, WITH BOTH TABLES ON THE `Ctx.arrs` CHANNEL.**

THE ANSWER IS `l4StepCost`'s OWN `cliff` FIELD — the very vector §25's `gLoop4Step_elab_cost`
proves of the elaborated circuit.  The two halves of the column therefore meet on a term, not on a
transcription.

WRITTEN AT `fW = e + 1`, exactly as §22's `cliffL3Step_app_value` is.  That is not a loss of
generality: `1 ≤ f` is the block's own `requires`, and it is what makes `cliffAdd(fW+1)`'s
`14·(e+2) − 15` and `cliffCmp(fW+1)`'s `11·(e+2) − 3` honest ℕ subtractions rather than clamped
ones.  Both are restated as `14·e + 13` / `13·e + 23` right where they are produced, so the chain
lands on `l4StepCost` literally and no arithmetic is deferred to the end.

THE SAME SUB-EXPRESSION AT TWO FUELS.  `.add`/`.mul` do not spend fuel but `.app` does, so
`fW + 1` is read at `F+3` inside `cliffLk`/`cliffAdd`/`cliffCmp`/`cliffVent`/`czVent` and at `F+4`
inside the two bare `2·(fW+1)`s.  One `have` cannot serve both — a fuel mismatch here is a TYPE
error, not a wrong number. -/
theorem cliffL4Step_app_value (F : Nat) (c : Ctx) (wE fE trE tE : SExpr)
    (wv e trv tv : Nat) (tanf tbar : Nat → Nat)
    (hanf : ∀ j, c.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ))
    (hbar : ∀ j, c.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ))
    (hw : SExpr.evalF gDefs (F + 4) c wE = ((wv : ℕ) : ℂ))
    (hf : SExpr.evalF gDefs (F + 4) c fE = (((e + 1 : ℕ)) : ℂ))
    (htr : SExpr.evalF gDefs (F + 4) c trE = ((trv : ℕ) : ℂ))
    (ht : SExpr.evalF gDefs (F + 4) c tE = ((tv : ℕ) : ℂ)) :
    SExpr.evalF gDefs (F + 5) c (SExpr.app "cliffL4Step" [wE, fE, trE, tE])
      = (((l4StepCost wv e tv trv tanf tbar).cliff : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := gCliffL4Step_lookup
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app_any gDefs (F + 4) c "cliffL4Step" "cliffL4Step" [wE, fE, trE, tE] d hfind,
      hparams, hbody, l4StepCost]
  set c1 : Ctx := { c with vars :=
      (["wW", "fW", "tr", "tOff"].zip
        ([wE, fE, trE, tE].map (fun a => SExpr.evalF gDefs (F + 4) c a))) ++ c.vars } with hc1
  have hw1 : c1.lookupVar "wW" = ((wv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hw]
  have hf1 : c1.lookupVar "fW" = (((e + 1 : ℕ)) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, hf]
  have htr1 : c1.lookupVar "tr" = ((trv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, htr]
  have ht1 : c1.lookupVar "tOff" = ((tv : ℕ) : ℂ) := by rw [hc1]; simp [Ctx.lookupVar, ht]
  have hanf1 : ∀ j, c1.lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ) := by rw [hc1]; exact hanf
  have hbar1 : ∀ j, c1.lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by rw [hc1]; exact hbar
  -- `fW + 1` at the two fuels it is read at
  have he3 : SExpr.evalF gDefs (F + 3) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 3) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  have he4 : SExpr.evalF gDefs (F + 4) c1 (SExpr.add (.var "fW") (.lit 1))
      = (((e + 2 : ℕ)) : ℂ) := by
    refine Eq.trans (evalF_add_nat gDefs (F + 4) c1 _ _ (e + 1) 1
      (by rw [evalF_var_any, hf1]) (evalF_lit_any _ _ _ _)) ?_
    push_cast; ring
  -- the second cube's offset, `tOff + 2^wW`
  have ht2 : SExpr.evalF gDefs (F + 3) c1
      (SExpr.add (.var "tOff") (SExpr.pow (.lit 2) (.var "wW"))) = (((tv + 2 ^ wv : ℕ)) : ℂ) :=
    evalF_add_nat gDefs (F + 3) c1 _ _ tv (2 ^ wv) (by rw [evalF_var_any, ht1])
      (evalF_pow_nat gDefs (F + 3) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
        (by rw [evalF_var_any, hw1]))
  -- the two ℕ-monus lines, restated where they are produced
  -- `Eq.trans` + `Nat.cast_inj`, NOT `rw … ; congr 1 ; omega`: `14·(e+2) − 15` and `14·e + 13`
  -- turn out to be DEFEQ (`Nat.mul` recurses on its second argument and `Nat.sub` peels 15
  -- successors), so `rw`'s own closing `rfl` fires and any tactic after it reports **"No goals to
  -- be solved"** — which reads as an arithmetic failure and is not one.  This form is correct
  -- whether or not the two are defeq.
  have hadd : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffAdd" [SExpr.add (.var "fW") (.lit 1)]) = (((14 * e + 13 : ℕ)) : ℂ) :=
    Eq.trans (cliffAdd_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  have hcmp : SExpr.evalF gDefs (F + 4) c1
      (SExpr.app "cliffCmp" [SExpr.add (.var "fW") (.lit 1)]) = (((11 * e + 19 : ℕ)) : ℂ) :=
    Eq.trans (cliffCmp_app_value (F + 3) c1 _ (e + 2) he3 (by omega))
      (Nat.cast_inj.mpr (by omega))
  exact evalF_add_nat gDefs (F + 4) c1 _ _ _
      (3 * (2 ^ (wv / 2) * 2 ^ (wv - wv / 2)))
    (evalF_add_nat gDefs (F + 4) c1 _ _ _
        (cliffPPTotalN (wv / 2) + cliffPPTotalN (wv - wv / 2)
          + 3 * (2 ^ (wv / 2) * 2 ^ (wv - wv / 2)))
      (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
        (evalF_add_nat gDefs (F + 4) c1 _ _ _ (11 * e + 19)
          (evalF_add_nat gDefs (F + 4) c1 _ _ _
              ((lookupPPCost wv (e + 2) (tv + 2 ^ wv) tanf).cliff)
            (evalF_add_nat gDefs (F + 4) c1 _ _ _
                (2 * popCount trv (e + 1 + 1) + 14 * (e + 1) + 2)
              (evalF_add_nat gDefs (F + 4) c1 _ _ _ (2 * (e + 2))
                (evalF_add_nat gDefs (F + 4) c1 _ _ _ (14 * e + 13)
                  (evalF_add_nat gDefs (F + 4) c1 _ _ (2 * wv)
                      ((lookupPPCost wv (e + 2) tv tanf).cliff)
                    (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 wv (evalF_lit_any _ _ _ _)
                      (by rw [evalF_var_any, hw1]))
                    (cliffLk_app_value F c1 _ _ _ wv (e + 2) tv tanf hanf1
                      (by rw [evalF_var_any, hw1]) he3 (by rw [evalF_var_any, ht1])))
                  hadd)
                (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
              (cliffBack_app_value (F + 1) c1 _ _ (e + 1) trv
                (by rw [evalF_var_any, hf1]) (by rw [evalF_var_any, htr1])))
            (cliffLk_app_value F c1 _ _ _ wv (e + 2) (tv + 2 ^ wv) tanf hanf1
              (by rw [evalF_var_any, hw1]) he3 ht2))
          hcmp)
        (evalF_mul_nat gDefs (F + 4) c1 _ _ 2 (e + 2) (evalF_lit_any _ _ _ _) he4))
      (cliffVent_app_value F c1 _ wv (by rw [evalF_var_any, hw1])))
    (evalF_mul_nat gDefs (F + 4) c1 _ _ 3 _ (evalF_lit_any _ _ _ _)
      (czParity_app_value (F + 3) c1 _ wv (by rw [evalF_var_any, hw1])))

/-! ### §26e **`gCtxL4S` — THE FIRST CONTEXT IN THIS FILE CARRYING *TWO* ARRAY CHANNELS**

**NO EXISTING CONTEXT HERE WOULD DO, AND THAT IS A REAL GAP AND NOT A COPY JOB.**  `gCtxPP`
(§20h) and `gCtxL3S` (§22d) each set `arrs := [("Tanf", …)]` — ONE channel — because every line they
serve reads `cxTable`, which reads `Tanf`.  `cliffL4Step` reads **both**: `cliffLk` → `cxTable` →
`Tanf[·]`, and `cliffVent`/`czVent` → `Tbar[·]`.

AND THE FAILURE MODE IF ONLY ONE WERE CARRIED IS SILENT, NOT LOUD.  `Ctx.lookupArr` is
`(arrs.find? …).getD (fun _ => 0)`: a missing channel reads **zero at every index**, so a column
proved at a one-table context would be TRUE and would test NOTHING about the other table — exactly
the defect §19 measured for `ctxOf` (`ctxOf_has_no_array_channel`).  §26f exercises the `Tbar`
channel on purpose for that reason.

The four VARIABLES are the four the `resource` block names — `w4`, `f`, `trunc`, `tOff` — read
off `Gidney2025.prog:846-850`, not guessed. -/
noncomputable def gCtxL4S (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) : Ctx :=
  { ctxOf gTopReq dim [("w4", w4), ("f", f), ("trunc", trunc), ("tOff", tOff)] with
    arrs := [ ("Tanf", fun j => ((tanf j : ℕ) : ℂ))
            , ("Tbar", fun j => ((tbar j : ℕ) : ℂ)) ] }

theorem gCtxL4S_vars (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).vars =
      [ ("dim", ((dim : ℕ) : ℂ)), ("w4", ((w4 : ℕ) : ℂ)), ("f", ((f : ℕ) : ℂ))
      , ("trunc", ((trunc : ℕ) : ℂ)), ("tOff", ((tOff : ℕ) : ℂ)) ] := rfl

/-- **BOTH TABLES ARE REACHABLE, AND THEY ARE DIFFERENT FUNCTIONS.**  The second conjunct is
    the one that would have been false had `arrs` been written with a single entry, or with the
    same name twice. -/
theorem gCtxL4S_arrs (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) (j : Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tanf" j = ((tanf j : ℕ) : ℂ)
  ∧ (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupArr "Tbar" j = ((tbar j : ℕ) : ℂ) := by
  constructor <;> simp [Ctx.lookupArr, gCtxL4S]

theorem look_l4w (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "w4" = ((w4 : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4f (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "f" = ((f : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4tr (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "trunc" = ((trunc : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

theorem look_l4t (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    (gCtxL4S dim w4 f trunc tOff tanf tbar).lookupVar "tOff" = ((tOff : ℕ) : ℂ) := by
  simp [Ctx.lookupVar, gCtxL4S_vars]

/-! ### §26f THE CONTROLS — SATISFIABILITY, AND THE TABLE-NOT-BLIND CHECK

AN UNSATISFIABLE HYPOTHESIS PASSES EVERY GATE, and a lemma that is only ever about `0` tests
nothing.  Each lemma above is exercised below at a CONCRETE point with a NONZERO answer. -/

/-- the five leaf lines, at `w4 = 4`, `f = 2`, `Tbar = id`, `W = 3`, `tOff = 0`.  Every number is
    nonzero and no two of them coincide. -/
theorem vent_spec_leaves_are_satisfiable :
    (11 * 5 - 3 : Nat) = 52
  ∧ cliffPPTotalN 3 = 28
  ∧ toffVentN 5 = 5
  ∧ (2 ^ 2 * 2 ^ 2 : Nat) = 16
  ∧ (cliffPPTotalN 2 + cliffPPTotalN 2 + 3 * (2 ^ 2 * 2 ^ 2)) = 70
  ∧ (2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4 : Nat) = 31
  ∧ (2 * (2 ^ 4 - 4 - 1) + 5 * 2 + 4 + toffVentN 4 : Nat) = 38 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **`cliffL4Step`'s ANSWER IS A SPECIFIC, LARGE, NONZERO NUMBER.**  At `w4 = 4`, `e = 1`
    (i.e. `f = 2`), `tOff = 0`, `trunc = 3`, `Tanf = Tbar = id`: `431` Cliffords, of which the two
    `cliffLk` cubes contribute `89` each and the two parity-grid vents `70 + 48`.  A step that
    priced to zero — or whose vent terms priced to zero — would satisfy the column and test nothing. -/
theorem cliffL4Step_value_is_nonzero_and_measured :
    (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).cliff = 407
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).toff = 31
  ∧ (l4StepCost 4 1 0 3 (fun i => i) (fun i => i)).meas = 38 :=
  ⟨by decide, by decide, by decide⟩

/-- THE PARITY GRID'S COUNT, THROUGH `czParity_app_value` ITSELF, at a two-table context: `16` cells
    at `n = 4`, at any `Tbar` — the grid guards every cell by a record parity, so the table chooses
    which records a cell reads, not whether the cell is there. -/
theorem czParity_app_value_is_sixteen (dim w4 f trunc tOff : Nat) (tanf tbar : Nat → Nat) :
    SExpr.evalF gDefs 64 (gCtxL4S dim w4 f trunc tOff tanf tbar)
        (SExpr.app "czParity" [.lit 4]) = ((16 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl, czParity_app_value 63 _ _ 4 (evalF_lit_any _ _ _ _)]
  norm_num

/-- AND THE `Tanf` CHANNEL IS STILL LOAD-BEARING: `cliffL4Step`'s two `cliffLk` cubes read `Tanf`,
    and `l4StepCost` moves when `Tanf` does.  `Tbar` no longer moves it (2026-10-09): the vent is a
    parity grid whose cell count reads no table. -/
theorem l4StepCost_reads_Tanf_and_not_Tbar :
    (l4StepCost 4 1 0 3 (fun i => i) (fun _ => 0)).cliff
      ≠ (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff
  ∧ (l4StepCost 4 1 0 3 (fun _ => 0) (fun i => i)).cliff
      = (l4StepCost 4 1 0 3 (fun _ => 0) (fun _ => 0)).cliff :=
  ⟨by decide, by decide⟩

/-! ### §26g **`gLoop4Step` — THE EIGHTEENTH COLUMN, WELDED**

§25 proved the circuit half (`gLoop4Step_elab_cost`, fuel `f + 32`); §26a-f built the spec half's
vocabulary.  They meet here, and they meet on `l4StepCost` — the SAME term on both sides, so the
weld is a composition and not a transcription. -/

qparmspec_def gL4StepReq from "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gLoop4Step"

theorem gLoop4Step_resource_is_the_parse :
    gL4StepReq.resource =
      [ (ResKey.toffoli, .app "toffL4Step" [.var "w4", .var "f"])
      , (ResKey.t, .mul (.lit 7) (.app "toffL4Step" [.var "w4", .var "f"]))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .app "measL4Step" [.var "w4", .var "f"])
      , (ResKey.clifford,
          .app "cliffL4Step" [.var "w4", .var "f", .var "trunc", .var "tOff"]) ] := rfl

/-- FIVE keys, all five `specCostOK`-constrained, and — as in §22 — **no hypothesis at all on the
    SPEC side**.  Writing `f = e + 1` is what buys that: it is the block's own `1 ≤ f`, and it makes
    `cliffAdd(f+1)`'s `14·(e+2) − 15` and `cliffCmp(f+1)`'s `11·(e+2) − 3` honest ℕ subtractions.
    `2 ≤ w4` is spent on the CIRCUIT half only (`lookupPP`'s `1 ≤ a`); `toffVent` needs no width
    hypothesis at all, because `n/2 ≤ n` holds for every `n`. -/
theorem gLoop4Step_R_count_parsed (dim w4 e trv tv : Nat) (tanf tbar : Nat → Nat) :
    specCostOK gL4StepReq gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (l4StepCost w4 e tv trv tanf tbar) := by
  intro key val hmem
  rw [gLoop4Step_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  have hw : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "w4")
      = ((w4 : ℕ) : ℂ) := by rw [evalF_var_any, look_l4w]
  have hf : SExpr.evalF gDefs 63 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar) (SExpr.var "f")
      = (((e + 1 : ℕ)) : ℂ) := by rw [evalF_var_any, look_l4f]
  have htoff : SExpr.evalF gDefs 64 (gCtxL4S dim w4 (e + 1) trv tv tanf tbar)
      (.app "toffL4Step" [.var "w4", .var "f"])
      = (((l4StepCost w4 e tv trv tanf tbar).toff : ℕ) : ℂ) := by
    simp only [l4StepCost]
    exact toffL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).toff) htoff
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).t) ?_
    rw [evalF_mul_nat gDefs 64 _ _ _ 7 _ (evalF_lit_any _ _ _ _) htoff]
    simp only [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).rot) ?_
    rw [evalF_lit_any]
    simp [l4StepCost]
  · refine toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).meas) ?_
    simp only [l4StepCost]
    exact measL4Step_app_value 61 _ _ _ w4 (e + 1) hw hf
  · exact toI_of_natCast_eq (m := (l4StepCost w4 e tv trv tanf tbar).cliff)
      (cliffL4Step_app_value 59 _ _ _ _ _ w4 e trv tv tanf tbar
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).1)
        (fun j => (gCtxL4S_arrs dim w4 (e + 1) trv tv tanf tbar j).2)
        (by rw [evalF_var_any, look_l4w]) (by rw [evalF_var_any, look_l4f])
        (by rw [evalF_var_any, look_l4tr]) (by rw [evalF_var_any, look_l4t]))

/-- **`gLoop4Step`'s COLUMN HOLDS** — `toffoli`, `t`, `clifford`, `rot`, `meas`, on the
    ELABORATED call, against a REAL `Tanf` AND a REAL `Tbar`.

THE `ArrEnv` IS LEFT GENERAL AND CONSTRAINED BY TWO `find?` HYPOTHESES, one per table.  §20i's
weld could hardcode `[("Tanf", tb)]` because `lookupPP` reads one table; a step that reads two must
say so, and the two `find?`s are what forbid an environment that carries only one.

FAITHFULNESS: `clifford`, `t` and `meas` are INTERNAL CONSISTENCY only.  Gidney 2025 publishes
Toffolis and qubits (`tbl:logical-costs`) and Additions|Lookups|Phaseups|Toffolis
(`tbl:subroutine-tallies`) — **no Clifford, T or measurement column exists in the paper**, so those
three keys say "the circuit agrees with our own `resource` line", never "the circuit agrees with
Gidney". -/
theorem gLoop4Step_R_count_parsed_holds (dim w4v e trv tv : Nat) (tanf tbar : Nat → Nat)
    (env : VarEnv) (off : Nat) (aenv : ArrEnv)
    (wE fE trE rbE abE adE pbE jE tE cbE : GExpr) (mm : MapExpr) (hm : mm.isId = true)
    (hanf : aenv.find? (fun p => p.1 == "Tanf") = some ("Tanf", tanf))
    (hbar : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tbar))
    (hwE : wE.eval env aenv = w4v) (hfE : fE.eval env aenv = e + 1)
    (htrE : trE.eval env aenv = trv) (htE : tE.eval env aenv = tv)
    (hw : 2 ≤ w4v)
    -- inherited from `gLoop4Step_elab_cost`: the flattened block lengthened the spine by four,
    --   and this is the slack that pays for it.  Fuel is the caller's free choice, so it costs
    --   nothing to supply — unlike four extra levels of elaboration depth.
    (hoff : 4 ≤ off) :
    SpecCost env aenv
      (elabAt gGadgets aenv (off + 32) env
        (Circ.call "gLoop4Step" [wE, fE, trE, rbE, abE, adE, pbE, jE, tE, cbE] mm))
      gL4StepReq gDefs 64 (gCtxL4S dim w4v (e + 1) trv tv tanf tbar) :=
  Meaning.SpecCost.intro
    (gLoop4Step_elab_cost env env off wE fE trE rbE abE adE pbE jE tE cbE mm hm
      w4v e tv trv tanf tbar hanf hbar hwE hfE htrE htE hw hoff)
    (gLoop4Step_R_count_parsed dim w4v e trv tv tanf tbar)

/-- ANTI-VACUITY, **INSIDE `gLoop4Step`'s OWN `requires`**, at the pre-flight's own admissible
    point `W4 = 2, ell = 2, j = 0, f = 2, trunc = 2000000, P = 1` widened to `w4 = 4`, with
    `i = 0`, `offL4 = 0` (a free program `param`, so this is a CHOICE and not a claim about a fixed
    constant), `resBase = accBase = 0`, `addrBase = 12`, `ppBase = 16`, `cb = 0`, `dim = 256`,
    `recTop = 64`, `acc < 2^(f+1) = 8`:

      `2 ≤ w4`                                        → `2 ≤ 4`                        ✓
      `1 ≤ f`                                         → `1 ≤ 2`                        ✓
      `0 < trunc`                                     → `0 < 2000000`                  ✓
      `ell + 1 ≤ W4*w4`                               → `3 ≤ 8`                        ✓
      `j < W4`                                        → `0 < 2`                        ✓
      `tOff = i*primeStride + offL4 + j*2*2^w4`       → `0 = 0 + 0 + 0`                ✓
      `acc + W4*(Mtrunc(765770679491,20) − 1) < trunc`→ `7 + 2*730294 < 2000000`       ✓
      `resBase ≤ accBase`                             → `0 ≤ 0`                        ✓
      `accBase + 3*(f+2) ≤ addrBase`                  → `0 + 12 = 12 ≤ 12`             ✓
      `addrBase + w4 ≤ ppBase`                        → `12 + 4 = 16 ≤ 16`             ✓
      `ppBase + 2^w4 ≤ dim`                           → `16 + 16 = 32 ≤ 256`           ✓
      `cb + 2*(2^w4−w4) + 5f + 2^(w4//2) + 2^(w4−w4//2) − w4 ≤ recTop`
                                                      → `0+24+10+4+4−4 = 38 ≤ 64`      ✓
      `recTop ≤ dim`                                  → `64 ≤ 256`                     ✓ -/
-- OFFSET 0 → 4 (2026-09-01).  `gLoop4Step_elab_cost` now carries `4 ≤ f`: the flattened
--   `@ shift(accBase):` block lengthened the spine by four links, and the deepest cell needs that
--   slack.  At `off = 0` the theorem is genuinely unavailable — `4 ≤ 0` is false — so this witness
--   moves to the first offset where it holds.  The FUEL is what it always effectively was
--   (`4 + 32 = 36`); only the bookkeeping is now honest about where the four came from.
theorem gLoop4Step_column_is_satisfiable :
    SpecCost [] [("Tanf", fun i => i), ("Tbar", fun i => i)]
      (elabAt gGadgets [("Tanf", fun i => i), ("Tbar", fun i => i)] (4 + 32) []
        (Circ.call "gLoop4Step"
          [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0,
           .lit 0] MapExpr.idM))
      gL4StepReq gDefs 64 (gCtxL4S 256 4 2 2000000 0 (fun i => i) (fun i => i)) :=
  gLoop4Step_R_count_parsed_holds 256 4 1 2000000 0 (fun i => i) (fun i => i) [] 4
    [("Tanf", fun i => i), ("Tbar", fun i => i)]
    (.lit 4) (.lit 2) (.lit 2000000) (.lit 0) (.lit 0) (.lit 12) (.lit 16) (.lit 0) (.lit 0)
    (.lit 0) MapExpr.idM rfl rfl rfl rfl rfl rfl rfl (by norm_num) (by norm_num)

/-- …and the witness prices to a NONZERO vector on FOUR of the five keys.  The `427` decomposes
    as `8 + 89 + 27 + 6 + 30 + 89 + 30 + 6 + 82 + 60`: two `cxCascade(4)`, two `lookupPP(4, 3)`
    cubes reading a REAL `Tanf` (`65 + 24` each), one `cliffAdd(3)`, two `mxDescending(3)`, the
    inlined `gidneyModAddBack` (`0 + 28 + 2` — `trunc = 2000000` is divisible by `2^7`, so its
    popcount below bit 3 is **zero**), one `gidneyCompare(3)`, and the two parity-grid vents `70`
    and `48`. -/
theorem gLoop4Step_witness_cost_is_nonzero :
    l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)
      = { t := 217, toff := 31, cliff := 403, meas := 38 } := by
  simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN, Cost.mk.injEq]
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **`Tanf` IS LOAD-BEARING; `Tbar` IS NOT (2026-10-09).**  `Tanf ≡ 0` drops `clifford` by
    `48` — the two `cxTable` terms, `Σ_{s<16} popCount(s,3) = 24` each.  `Tbar ≡ 0` changes nothing:
    the vent is a record-parity grid charged three Cliffords a cell whatever the table. -/
theorem gLoop4Step_column_reads_Tanf_not_Tbar :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).cliff = 403
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun _ => 0)).cliff = 403
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun i => i)).cliff = 355
  ∧ (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).cliff = 355 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [l4StepCost, lookupPPCost, cxTableN, cliffPPTotalN, toffVentN]; decide

/-- **THE VENT IS NOT FREE, AND IT IS NOT INVISIBLE.**  `toffVent` moves the Toffoli AND the
    measurement lines and NOT the Clifford line; `czParity` moves the Clifford line and NOT the
    Toffoli line.  Both are checked here because a ledger that folded them together would agree on
    the total and be wrong on both keys. -/
theorem gLoop4Step_vent_moves_the_right_keys :
    (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = 2 * (2 ^ 4 - 4 - 1) + 3 * 2 + 1 + toffVentN 4
  ∧ toffVentN 4 = 2
  ∧ (l4StepCost 4 1 0 2000000 (fun i => i) (fun i => i)).toff
      = (l4StepCost 4 1 0 2000000 (fun _ => 0) (fun _ => 0)).toff :=
  ⟨rfl, by decide, rfl⟩

theorem gLoop4Step_unelaborated_call_refuses_to_price (env : VarEnv) (tanf tbar : Nat → Nat) :
    Circ.cost? env [("Tanf", tanf), ("Tbar", tbar)]
      (Circ.call "gLoop4Step"
        [.lit 4, .lit 2, .lit 2000000, .lit 0, .lit 0, .lit 12, .lit 16, .lit 0, .lit 0, .lit 0]
        MapExpr.idM) = none :=
  rfl

#print axioms gLoop4Step_resource_is_the_parse
#print axioms gLoop4Step_R_count_parsed
#print axioms gLoop4Step_R_count_parsed_holds
#print axioms gLoop4Step_column_is_satisfiable
#print axioms gLoop4Step_witness_cost_is_nonzero
#print axioms gLoop4Step_column_reads_Tanf_not_Tbar
#print axioms gLoop4Step_vent_moves_the_right_keys
#print axioms gLoop4Step_unelaborated_call_refuses_to_price

#print axioms gCliffCmp_lookup
#print axioms gToffVent_lookup
#print axioms gCzParity_lookup
#print axioms gCliffVent_lookup
#print axioms gToffL4Step_lookup
#print axioms gMeasL4Step_lookup
#print axioms gCliffL4Step_lookup
#print axioms cliffCmp_app_value
#print axioms cliffPPTotal_app_value
#print axioms toffVent_app_value
#print axioms czParity_app_value
#print axioms cliffVent_app_value
#print axioms toffL4Step_app_value
#print axioms measL4Step_app_value
#print axioms cliffL4Step_app_value
#print axioms gCtxL4S_arrs
#print axioms vent_spec_leaves_are_satisfiable
#print axioms cliffL4Step_value_is_nonzero_and_measured
#print axioms czParity_app_value_is_sixteen
#print axioms l4StepCost_reads_Tanf_and_not_Tbar

#print axioms gLoop3_R_count_parsed_holds
#print axioms gLoop3_column_is_satisfiable
#print axioms gLoop3_witness_cost_is_nonzero
#print axioms gLoop3_unelaborated_call_refuses_to_price
#print axioms cliffL3_evalF
#print axioms toffL3_evalF
#print axioms measL3_evalF

#print axioms gLoop3_elab_cost
#print axioms accYSwapG_elab_cost
#print axioms cost_forRange_sum_bdd
#print axioms gLoop3Step_R_count_parsed_holds
#print axioms gLoop3Step_column_is_satisfiable
#print axioms gLoop3Step_witness_cost_is_nonzero
#print axioms gLoop3Step_column_is_not_table_blind
#print axioms l3StepCost_moves_with_modulus
#print axioms gLoop3Step_unelaborated_call_refuses_to_price
#print axioms gLoop3Step_elab_cost
#print axioms gidneyModAddSub_elab_cost
#print axioms gidneyModAddBackRec_elab_cost
#print axioms cliffL3Step_app_value
#print axioms cliffBack_app_value
#print axioms toffL3Step_app_value
#print axioms measL3Step_app_value

#print axioms gLoop1_R_count_parsed_holds
#print axioms gLoop1_column_is_satisfiable
#print axioms gLoop1_witness_cost_is_nonzero
#print axioms gLoop1_column_is_not_table_blind
#print axioms gLoop1_unelaborated_call_refuses_to_price
#print axioms gLoop1_elab_cost
#print axioms cliffL1_evalF
#print axioms toffL1_evalF
#print axioms measL1_evalF
#print axioms cliffLk_app_value
#print axioms toffLk_app_value
#print axioms l1_trip_lt
#print axioms gLookupPP_R_count_parsed_holds
#print axioms gLookupPP_column_is_satisfiable
#print axioms gLookupPP_witness_cost_is_nonzero
#print axioms gLookupPP_column_is_not_table_blind
#print axioms gLookupPP_channels_carry_one_table
#print axioms gLookupPP_unelaborated_call_refuses_to_price
#print axioms gLookupPP_elab_cost
#print axioms gLookupPP_table_cost
#print axioms gPowerProduct_elab_cost
#print axioms gPowerProductRelease_elab_cost
#print axioms cliffLk_evalF
#print axioms toffLk_evalF
#print axioms cxTable_app_value
#print axioms powerProduct_cost_at_four_widths
#print axioms powerProductRelease_cost_at_four_widths
#print axioms lookupPP_cliffPPTotal_at_four_widths
#print axioms ctxOf_has_no_array_channel
#print axioms lookupPP_table_is_load_bearing
#print axioms lookupPP_cxTable_is_the_only_table_term
#print axioms cost_unrollAsc_sum_bdd
#print axioms cost_call_forRange_sum_bdd
#print axioms cost_call_head_forRange_sum_bdd
#print axioms cif_fan_cost
#print axioms cif_fan_cost_is_satisfiable
#print axioms gQftMeasure_R_count_parsed_holds
#print axioms gQftMeasure_column_is_satisfiable
#print axioms gQftMeasure_elab_cost
#print axioms cliffQft_evalF
#print axioms cliffGrad_app_value
#print axioms gQftMeasure_min_guard_is_live
#print axioms gLoop2_cell_is_wrong_out_of_range
#print axioms cost_unrollAsc_sum_bdd_is_satisfiable
#print axioms gLoop2_R_count_parsed_holds
#print axioms gUnloop2_R_count_parsed_holds
#print axioms gLoop2_column_is_satisfiable
#print axioms gUnloop2_column_is_satisfiable
#print axioms gLoop2_elab_cost
#print axioms gUnloop2_elab_cost
#print axioms cliffL2_evalF
#print axioms cliffU2_evalF
#print axioms toffL2_evalF
#print axioms toffU2_evalF
#print axioms gLoop2_and_gUnloop2_differ
#print axioms gLoop2Step_R_count_parsed_holds
#print axioms gUnloop2Step_R_count_parsed_holds
#print axioms gLoop2Step_column_is_satisfiable
#print axioms gUnloop2Step_column_is_satisfiable
#print axioms cliffL2Step_evalF
#print axioms cliffU2Step_evalF
#print axioms gLoop2Step_and_gUnloop2Step_differ
#print axioms embed_is_cost_transparent
#print axioms gidneyModAddBack_R_count_parsed_holds
#print axioms gidneyModAddBack_column_is_satisfiable
#print axioms gidneyModAddBack_elab_cost
#print axioms gidneyAddNoCarry_elab_cost
#print axioms gConditionalAddPNC_elab_cost
#print axioms gAddConstNoCarry_elab_cost
#print axioms gPrepMaskedP_elab_cost
#print axioms gPrepConst_elab_cost
#print axioms cliffBack_evalF
#print axioms gPopCountBelow_app_value
#print axioms gPrepMasked_popcounts_differ
#print axioms gidneyModAddBack_unelaborated_call_refuses_to_price
#print axioms gGadgets_count
#print axioms gGradientPrep_R_count_parsed_holds
#print axioms gGradientPrep_column_is_satisfiable
#print axioms gRelease_elab_cost
#print axioms gidneyMeasInteriorRev_elab_cost
#print axioms gidneyForwardProp_elab_cost
#print axioms gidneyMeasReverse_elab_cost
#print axioms gidneyCompare_elab_cost
#print axioms gidneyCompare_R_count_parsed_holds
#print axioms gidneyCompare_column_is_satisfiable
#print axioms gidneyCompare_unelaborated_call_refuses_to_price
#print axioms cliffCmp_evalF
#print axioms gidneyCompare_measured_costs
#print axioms gidneyCompare_clifford_key_agrees
#print axioms gidneyCompare_four_of_five_keys_hold
#print axioms gradPrep_split_is_visible
#print axioms cxCascade_R_count_parsed_holds
#print axioms scatterBand_R_count_parsed_holds
#print axioms mxDescending_R_count_parsed_holds
#print axioms mzDescending_R_count_parsed_holds
#print axioms ventCorrectAt_R_count_parsed_holds
#print axioms cxCascade_column_is_satisfiable
#print axioms scatterBand_column_is_satisfiable
#print axioms mxDescending_column_is_satisfiable
#print axioms mzDescending_column_is_satisfiable
#print axioms ventCorrectAt_column_is_satisfiable
#print axioms cxCascade_unelaborated_call_refuses_to_price
#print axioms mxDescending_unelaborated_call_refuses_to_price
#print axioms mx_and_mz_do_not_cost_the_same

end FormalRV.Audit.Gidney2025.ResourceProof
