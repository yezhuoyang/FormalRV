/-
  FormalRV.Examples.Lookup.Parsed — **LOOKUP'S `resource` COLUMN, AS A PARSE OF `LookupLegacy.prog`.**

  ## WHAT WAS MISSING

  `FormalRV/Examples/Lookup/LookupLegacy.prog` carried ONE spec line — `requires` — until 2026-08-21.  Its
  `resource`, `outcomes` and the whole `define` block lived only in the design corpus
  (`FormalRV/QParamSpec/QParam/Lookup.prog`).  They are ported now, and this file states the `R_count` column AS the
  parse and proves it by reusing `LookupResource.lookup_R_count_holds`.

  ## ⚠ THE THING THAT MADE THIS LANE DIFFERENT FROM THE OTHER FOUR

  DJ's and Grover's `resource` lines are arithmetic in the parameters.  Lookup's `clifford` is

      7 * (2^d - 1) + 1 + (Σ k < 2^d . wordPop(W, T[k]))

  — a `Σ` over a `define` CALL over an ARRAY READ, with a SECOND `Σ` inside the callee's body
  (`wordPop(n, x) = Σ m < n . bit(x, m)`, `bit(e, k) = (e >> k) % 2`).  Three of the language's
  hardest arms at once, and `.app` is the ONE fuel-consuming constructor.

  ★ THE ANSWER WAS NOT A FOURTH BESPOKE POPCOUNT LEMMA.  `QParamEval.evalF_sum_nat` states the
  general fact once — *a `Σ` whose body reads as a ℕ-valued function of the index reads as that
  function's ℕ sum* — and this file applies it twice, at two different fuels, with `evalF_app_any`
  peeling one `define` in between.  ⚠ THE FUEL IS PART OF THE MEANING: the outer `Σ` runs at 64, the
  `wordPop` body at 63, the `bit` body at 62, and each step is a THEOREM about that fuel, not an
  approximation of an idealised evaluator.

  ⚠ **AND THE PARAMETER SHADOWING IS REAL AND CORRECT.**  `bit`'s second parameter is named `k` —
  the SAME name the outer `Σ` binds.  `evalF`'s `.app` arm PREPENDS the callee's parameters to
  `c.vars`, so `bit`'s `k` shadows the table index `k`, which is what the corpus intends.  Had the
  arm appended instead, `bit(x, m)` would have read the ROW index as the BIT index and this file
  would have proved a false cost with no visible symptom.
-/
import FormalRV.Examples.Lookup.Resource
import FormalRV.QParamSpec.QParam.QParamBinding
import FormalRV.QParamSpec.QParam.QParamCompose
import FormalRV.QParamSpec.QParam.QParamLayering
import FormalRV.QParamSpec.QParam.QParamEval
open FormalRV.QParamSpec

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Lookup.Parsed

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang

/-! ## §1 THE CONTEXT — and it is the FIRST lane to need `arrs`

⚠ `Binding.ctxOf` builds `vars` only.  Lookup's `resource` READS THE TABLE, so its context must
carry `arrs`, and it must carry the SAME padding function `LookupResource` proves its cost against
(`FormalRV.Examples.Lookup.Spec.lookupAenv tbl = [("T", fun k => tbl.getD k 0)]`).  If the two disagreed, `T[k]` would read
`0`, the `Σ` would evaluate to `0`, and the `clifford` row would assert `7*(2^d−1)+1` — a smaller,
FALSE number that no build would flag. -/

noncomputable def lkBase (dim : Nat) (tbl : List Nat) (env : VarEnv) : Ctx :=
  { vars := ("dim", ((dim : ℕ) : ℂ)) :: env.map (fun p => (p.1, ((p.2 : ℕ) : ℂ)))
  , arrs := [("T", fun k => ((tbl.getD k 0 : ℕ) : ℂ))] }

noncomputable def lkCtx (dim : Nat) (tbl : List Nat) (env : VarEnv) : Ctx :=
  { lkBase dim tbl env with rbase := match lookupReq.qWidth with
      | some w => toN (SExpr.evalF [] 64 (lkBase dim tbl env) w)
      | none   => 0 }

theorem lkCtx_vars (dim : Nat) (tbl : List Nat) (env : VarEnv) :
    (lkCtx dim tbl env).vars = (lkBase dim tbl env).vars := rfl

theorem lkCtx_arrs (dim : Nat) (tbl : List Nat) (env : VarEnv) :
    (lkCtx dim tbl env).arrs = [("T", fun k => ((tbl.getD k 0 : ℕ) : ℂ))] := rfl

/-- ★ The table reads back as the lane's own padded getter — the bridge that stops the `Σ` from
    silently reading a table of zeroes. -/
theorem lkCtx_lookupT (dim : Nat) (tbl : List Nat) (env : VarEnv) (k : Nat) :
    (lkCtx dim tbl env).lookupArr "T" k = ((tbl.getD k 0 : ℕ) : ℂ) := by
  simp [Ctx.lookupArr, lkCtx_arrs]

/-- The seven `params` names read back as the ℕ they were bound to. -/
theorem lk_look (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) (s : String) (v : Nat)
    (h : (s, v) ∈ FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct) (hd : s ≠ "dim") :
    (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)).lookupVar s
      = ((v : ℕ) : ℂ) := by
  simp only [Ctx.lookupVar, lkCtx_vars, lkBase, FormalRV.Examples.Lookup.Spec.lookupEnv] at *
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
    simp_all

theorem look_d (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) :
    (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)).lookupVar "d"
      = ((d : ℕ) : ℂ) :=
  lk_look dim tbl d W ab nb pb ps ct "d" d (by simp [FormalRV.Examples.Lookup.Spec.lookupEnv]) (by decide)

theorem look_W (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) :
    (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)).lookupVar "W"
      = ((W : ℕ) : ℂ) :=
  lk_look dim tbl d W ab nb pb ps ct "W" W (by simp [FormalRV.Examples.Lookup.Spec.lookupEnv]) (by decide)

/-! ## §2 ★★★★★ THE `resource` LINE **IS** THE PARSE -/

theorem lookup_resource_is_the_parse :
    lookupReq.resource =
      [ (ResKey.toffoli, .sub (.pow (.lit 2) (.var "d")) (.lit 1))
      , (ResKey.t, .mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1)))
      , (ResKey.clifford,
          .add (.add (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1))) (.lit 1))
            (.sum "k" (.pow (.lit 2) (.var "d"))
              (.app "wordPop" [.var "W", .idx "T" (.var "k")])))
      , (ResKey.rot, .lit 0)
      , (ResKey.meas, .sub (.pow (.lit 2) (.var "d")) (.lit 1))
      , (ResKey.toffdepth, .sub (.pow (.lit 2) (.var "d")) (.lit 1)) ] := rfl

/-- ⚠ **THE DEFINE COLUMN IS REAL, AND `wordPop` IS THE ONE THE `Σ` CALLS.**  Without this the
    `.app` arm would find nothing, return `0`, and the `clifford` row would be a smaller number. -/
theorem lookup_wordPop_is_the_parse :
    lookupDefs.find? (fun p => p.1 == "wordPop")
      = some ("wordPop", { params := ["n", "x"], second := []
                         , body := .sum "m" (.var "n") (.app "bit" [.var "x", .var "m"]) }) := rfl

theorem lookup_bit_is_the_parse :
    lookupDefs.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e", "k"], second := []
                     , body := .mod (.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

/-- ★ every key Lookup writes is a key something can CHECK -/
theorem lookup_resource_is_fully_meant : resourceIsFullyMeant lookupReq := by
  intro k v hmem
  rw [lookup_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, _⟩|⟨rfl, _⟩|⟨rfl, _⟩|⟨rfl, _⟩|⟨rfl, _⟩|⟨rfl, _⟩ <;> rfl

/-! ## §3 ★★★★★★ THE NESTED `Σ` — TWO APPLICATIONS OF ONE GENERAL RULE

The chain, fuel by fuel:

| step | fuel | what |
|---|---|---|
| `Σ k < 2^d . wordPop(W, T[k])` | 64 | `evalF_sum_nat`, `g k = wordPop W (tbl.getD k 0)` |
| `wordPop(W, T[k])` | 64 → 63 | `evalF_app_any` binds `n ↦ W`, `x ↦ T[k]` |
| `Σ m < n . bit(x, m)` | 63 | `evalF_sum_nat`, `g m = if (T[k]).testBit m then 1 else 0` |
| `bit(x, m)` | 63 → 62 | `evalF_app_any` binds `e ↦ T[k]`, `k ↦ m` — ⚠ SHADOWING the row index |
| `(e >> k) % 2` | 62 | `evalF_bit_any` |
-/

/-- ⚠ STATED SEPARATELY, NOT INLINE.  Inside `evalF_wordPop_call` the `induction W` generalises
    every hypothesis that mentions `W` — including the three context lookups — and the inductive
    hypothesis becomes unusable.  This is the ℕ-level fact, with no `Ctx` in sight. -/
theorem sum_bits_eq_wordPop (W x : Nat) :
    ((List.range W).map (fun m => if x.testBit m then 1 else 0)).sum
      = FormalRV.Examples.Lookup.Spec.wordPop W x := by
  rw [FormalRV.Examples.Lookup.Spec.wordPop]
  induction W with
  | zero => simp
  | succ t ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.filter_append,
        List.length_append]
      by_cases h : x.testBit t <;> simp [h]

/-- The `bit(x, m)` call, at the fuel the inner `Σ` hands it. -/
theorem evalF_bit_call (f : Nat) (c : Ctx) (x m : Nat)
    (hx : c.lookupVar "x" = ((x : ℕ) : ℂ)) (hm : c.lookupVar "m" = ((m : ℕ) : ℂ)) :
    SExpr.evalF lookupDefs (f + 1) c (.app "bit" [.var "x", .var "m"])
      = ((if x.testBit m then 1 else 0 : ℕ) : ℂ) := by
  rw [evalF_app_any lookupDefs f c "bit" "bit" _ _ lookup_bit_is_the_parse]
  refine evalF_bit_any lookupDefs f _ "e" "k" x m ?_ ?_
  · show SExpr.evalF lookupDefs f c (.var "x") = _
    rw [evalF_var_any, hx]
  · show SExpr.evalF lookupDefs f c (.var "m") = _
    rw [evalF_var_any, hm]

/-- ★★★ **`wordPop(W, T[k])` READS AS THE LANE'S OWN `wordPop`.**  ⚠ `FormalRV.Examples.Lookup.Spec.wordPop W x` is
    `QParamEval.popCount x W` with the arguments swapped; that is the last equality below. -/
theorem evalF_wordPop_call (f : Nat) (c : Ctx) (tbl : List Nat) (W k : Nat)
    (hW : c.lookupVar "W" = ((W : ℕ) : ℂ))
    (hT : ∀ j, c.lookupArr "T" j = ((tbl.getD j 0 : ℕ) : ℂ))
    (hk : c.lookupVar "k" = ((k : ℕ) : ℂ)) :
    SExpr.evalF lookupDefs (f + 1 + 1) c (.app "wordPop" [.var "W", .idx "T" (.var "k")])
      = ((FormalRV.Examples.Lookup.Spec.wordPop W (tbl.getD k 0) : ℕ) : ℂ) := by
  rw [evalF_app_any lookupDefs (f + 1) c "wordPop" "wordPop" _ _ lookup_wordPop_is_the_parse]
  have hWv : SExpr.evalF lookupDefs (f + 1) c (.var "W") = ((W : ℕ) : ℂ) := by
    rw [evalF_var_any, hW]
  have hTv : SExpr.evalF lookupDefs (f + 1) c (.idx "T" (.var "k"))
      = ((tbl.getD k 0 : ℕ) : ℂ) := by
    rw [evalF_idx_any, evalF_var_any, hk]
    simp only [toN, toI_natCast, Int.toNat_natCast]
    exact hT k
  set c' : Ctx :=
    { c with vars := (["n", "x"].zip
        (List.map (fun a => SExpr.evalF lookupDefs (f + 1) c a)
          [SExpr.var "W", SExpr.idx "T" (SExpr.var "k")])) ++ c.vars } with hc'
  -- ⚠ `rfl`, and that is the point: the `.app` arm's substitution is a LIST PREPEND, so the two
  --   callee bindings are found by ordinary `find?` computation.
  have hn' : c'.lookupVar "n" = ((W : ℕ) : ℂ) := by
    rw [hc']; show SExpr.evalF lookupDefs (f + 1) c (.var "W") = _; exact hWv
  have hx' : c'.lookupVar "x" = ((tbl.getD k 0 : ℕ) : ℂ) := by
    rw [hc']; show SExpr.evalF lookupDefs (f + 1) c (.idx "T" (.var "k")) = _; exact hTv
  refine (evalF_sum_nat lookupDefs (f + 1) c' "m" (.var "n") _ W
      (fun m => if (tbl.getD k 0).testBit m then 1 else 0) ?_ ?_).trans ?_
  · rw [evalF_var_any, hn']
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    refine evalF_bit_call f _ (tbl.getD k 0) j ?_ ?_
    · have hsh : (c'.withVar "m" ((j : ℕ) : ℂ)).lookupVar "x" = c'.lookupVar "x" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [hsh, hx']
    · simp [Ctx.withVar, Ctx.lookupVar]
  · -- the ℕ sum IS the lane's `wordPop`
    congr 1
    exact sum_bits_eq_wordPop W (tbl.getD k 0)

/-! ## §4 ★★★★★★ THE COLUMN — `R_count` STATED AS THE PARSE, AND PROVED -/

/-- `2^d − 1` crosses the ℂ boundary.  ⚠ `evalF`'s `.sub` is TRUE subtraction, so the ℕ `-` on the
    right is only the same number because `1 ≤ 2^d`. -/
private theorem csub1 (e : Nat) :
    ((2 ^ e : ℕ) : ℂ) - ((1 : ℕ) : ℂ) = (((2 ^ e - 1 : ℕ) : ℕ) : ℂ) := by
  rw [Nat.cast_sub Nat.one_le_two_pow]

/-- ★★★★★ **THE OUTER `Σ` READS AS THE LANE'S `tablePop`.**  `evalF_sum_nat` again — the same rule
    the inner `Σ` used, at a different fuel over a different body. -/
theorem lookup_evalF_tablePop (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) :
    SExpr.evalF lookupDefs 64 (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct))
        (.sum "k" (.pow (.lit 2) (.var "d")) (.app "wordPop" [.var "W", .idx "T" (.var "k")]))
      = ((FormalRV.Examples.Lookup.Spec.tablePop d W tbl : ℕ) : ℂ) := by
  refine (evalF_sum_nat lookupDefs 64 _ "k" (.pow (.lit 2) (.var "d")) _ (2 ^ d)
      (fun k => FormalRV.Examples.Lookup.Spec.wordPop W (tbl.getD k 0)) ?_ ?_).trans ?_
  · rw [evalF_pow_two_var lookupDefs 64 _ "d" d (look_d dim tbl d W ab nb pb ps ct)]
    simp only [toN, toI_natCast, Int.toNat_natCast]
  · intro j _
    refine evalF_wordPop_call 62 _ tbl W j ?_ ?_ ?_
    · have hsh : (_root_.FormalRV.QParamSpec.QParamSpec.Ctx.withVar
          (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)) "k"
          ((j : ℕ) : ℂ)).lookupVar "W"
        = (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)).lookupVar "W" := by
        simp [Ctx.withVar, Ctx.lookupVar]
      rw [hsh, look_W]
    · intro i
      show (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)).lookupArr "T" i = _
      exact lkCtx_lookupT dim tbl _ i
    · simp [Ctx.withVar, Ctx.lookupVar]
  · congr 1
    rw [FormalRV.Examples.Lookup.Spec.tablePop, FormalRV.Examples.Lookup.Spec.foldl_add_eq_sum, Nat.zero_add]

/-- ★★★★★★ **LOOKUP'S `R_count` COLUMN, AS THE PARSED OBLIGATION.**

Six keys parsed; five constrained by `specCostOK` and the sixth (`toffdepth`) owned by
`specLayeringOK` — see §V for why that one is only STATED. -/
theorem lookup_R_count_parsed (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) :
    specCostOK lookupReq lookupDefs 64
      (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct))
      (FormalRV.Examples.Lookup.Spec.lookupCost d W tbl) := by
  intro key val hmem
  rw [lookup_resource_is_the_parse] at hmem
  have hd := look_d dim tbl d W ab nb pb ps ct
  have hpow := evalF_pow_two_var lookupDefs 64
    (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)) "d" d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine toI_of_natCast_eq (m := (2 ^ d - 1)) ?_
    rw [evalF_sub', hpow, evalF_lit', csub1]
  · refine toI_of_natCast_eq (m := 7 * (2 ^ d - 1)) ?_
    rw [evalF_mul', evalF_lit', evalF_sub', hpow, evalF_lit', csub1]
    push_cast
    rfl
  · refine toI_of_natCast_eq
      (m := 7 * (2 ^ d - 1) + 1 + FormalRV.Examples.Lookup.Spec.tablePop d W tbl) ?_
    rw [evalF_add', evalF_add', evalF_mul', evalF_lit', evalF_sub', hpow, evalF_lit', csub1,
      lookup_evalF_tablePop]
    push_cast
    rfl
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · refine toI_of_natCast_eq (m := (2 ^ d - 1)) ?_
    rw [evalF_sub', hpow, evalF_lit', csub1]
  · trivial

/-- ★★★★★★ **AND IT HOLDS ON THE REAL PROGRAM.**

⚠ THE `∃ cost, … = some cost` HALF IS LOAD-BEARING: `Circ.cost?` is `none` on any un-inlined
`call`, so a `∀`-shaped wrapper would be satisfied by a program that REFUSES TO PRICE. -/
theorem lookup_R_count_parsed_holds (dim : Nat) (tbl : List Nat) (d W ab nb pb ps ct : Nat) :
    ∃ cost : Cost,
      Circ.cost? (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)
        (FormalRV.Examples.Lookup.Spec.lookupAenv tbl)
        (Circ.pevalAt FormalRV.Examples.Lookup.Spec.lookupGenv (FormalRV.Examples.Lookup.Spec.lookupAenv tbl)
          (FormalRV.Examples.Lookup.Spec.lookupRknown d) (FormalRV.Examples.Lookup.Spec.lookupRfuel d)
          FormalRV.Examples.Lookup.Spec.lookupProg) = some cost
      ∧ specCostOK lookupReq lookupDefs 64
          (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct)) cost := by
  obtain ⟨ce, hsym, hR⟩ := FormalRV.Examples.Lookup.Spec.lookup_R_count_holds d tbl
  refine ⟨FormalRV.Examples.Lookup.Spec.lookupCost d W tbl, ?_, ?_⟩
  · have hs := FormalRV.Shor.Program.GateLang.costSymN_sound
      (FormalRV.Examples.Lookup.Spec.lookupAenv tbl) _ 0 ce
      (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct) hsym
    rw [show Circ.cost? _ _ _ = Circ.costN? 0 _ _ _ from rfl, hs, hR W ab nb pb ps ct]
  · exact lookup_R_count_parsed dim tbl d W ab nb pb ps ct

/-- ⚠⚠★★★★★ **THE DISCRIMINATING CONTROL: A TABLE-BLIND COST IS REFUSED.**

§1's warning is that a context whose `arrs` misses `T` makes `T[k]` read `0`, the `Σ` collapse, and
the `clifford` row assert `7*(2^d−1)+1`.  This theorem says the column would CATCH that — so the
`Σ` is doing work, and `lookup_R_count_parsed` is not satisfied by an arbitrary `Cost`. -/
theorem lookup_resource_refutes_a_table_blind_cost (dim : Nat) (tbl : List Nat)
    (d W ab nb pb ps ct : Nat) (hpop : FormalRV.Examples.Lookup.Spec.tablePop d W tbl ≠ 0) :
    ¬ specCostOK lookupReq lookupDefs 64
        (lkCtx dim tbl (FormalRV.Examples.Lookup.Spec.lookupEnv d W ab nb pb ps ct))
        { FormalRV.Examples.Lookup.Spec.lookupCost d W tbl with cliff := 7 * (2 ^ d - 1) + 1 } := by
  intro h
  have hgood := lookup_R_count_parsed dim tbl d W ab nb pb ps ct
  have hmem : (ResKey.clifford,
      (SExpr.add (.add (.mul (.lit 7) (.sub (.pow (.lit 2) (.var "d")) (.lit 1))) (.lit 1))
        (.sum "k" (.pow (.lit 2) (.var "d"))
          (.app "wordPop" [.var "W", .idx "T" (.var "k")])))) ∈ lookupReq.resource := by
    rw [lookup_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hgood _ _ hmem
  dsimp only at h1 h2
  rw [← h1] at h2
  simp only [FormalRV.Examples.Lookup.Spec.lookupCost] at h2
  omega

/-! ## §V WHAT THIS FILE DOES **NOT** CLAIM

⚠ **`toffdepth` IS PARSED AND NOT PROVED.**  `FormalRV.Examples.Lookup.Spec.lookupRdepth` asserts
`toffoliDepth = 2^d − 1` and `maxLayerWidth ≤ 1` on the real `lookupElab`, and NOTHING in the tree
discharges it: `FormalRV/QParamSpec/LookupDepth.lean` builds the missing scheduler rung (`RippleC`, a
Clifford that CARRIES the frontier) and proves `Ripple` cannot do Lookup — but it stops at a
three-operation demonstration, not at the unary tree.  So this file leaves `specLayeringOK` for the
`toffdepth` key OPEN, and says so rather than shipping a `toffdepth` no one checks.

⚠ **`assumes`/`ensures` ARE NOT PORTED.**  Lookup's `ensures` is a SUPERPOSITION over table rows
(`Σ k < 2^d . α(k) * (|k⟩ ⊗ |xorLow(W, y, T[k])⟩ ⊗ |0⟩ ⊗ |1⟩)`), and `Lookup.lean`'s own
`lookup_S` is a MIXTURE — `specTriple`'s general-ket branch demands a RANK-ONE `v * vᴴ`.  That is a
language gap, not a proof gap; the `define`s the two lines need (`xorLow`, `posAt`, `posSeg`) ARE
parsed above, so the port is blocked only on the meaning function.

⚠ **THE TWO GADGETS CARRY NO SPEC BLOCK.**  `unaryQROMCoh` and `unaryQROMSegCoh` have `resource`
lines in `FormalRV/QParamSpec/QParam/Lookup.prog`; they are not ported, because neither has a per-gadget cost lemma
in `LookupResource.lean` to weld to — that file proves the cost of the WHOLE tree by induction
(`seg_ConvC`) on the symbolic rail, never a standalone `unaryQROMSegCoh` `Cost`. -/

end FormalRV.Examples.Lookup.Parsed
