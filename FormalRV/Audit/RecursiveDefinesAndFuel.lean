/-
  FormalRV.Audit.RecursiveDefinesAndFuel —
  ★★★★★★★ **WHY `SExpr.evalF` HAS FUEL, EXACTLY HOW MUCH OF IT IS AVOIDABLE, AND THE MIGRATION.**

  ── THE QUESTION ─────────────────────────────────────────────────────────────
  `Circ`'s loops are BOUNDED (`forRange lo hi`), so the circuit layer needs no fuel for them — the
  `elabAt` fuel is for `Circ.call` and counts AST/call DEPTH, not iterations.  The fuel that shows
  up in row statements as `2*k + F + 5` is a different one: `SExpr.evalF`'s, and it exists for
  exactly one reason, which the evaluator says itself:

      -- ⚠ THE ONLY FUEL-CONSUMING ARM.  A `define` may be recursive, so this is where divergence
      -- would live if it lived anywhere; at zero fuel the call yields `0` rather than getting stuck.
      | 0, _, .app _ _ => 0                                  (QParamExpr.lean:438)

  ★ CONFIRMING THE INTUITION: `.sum` and `.prod` — the expression-level analogue of a loop — pass
  fuel through UNCHANGED.  Bounded iteration spends none.  Only `define` application does.

  ── THE CENSUS (measured over all 34 `.prog` files, 386 distinct `define`s) ──
  * **47** `define`s have the recursive shape `f(0, …)` / `f(k+1, …)`.
  * **38** of them are LIVE — reachable from a `requires`/`assumes`/`ensures`/`outcomes`/`resource`
    column by forward closure through the call graph.  (9 are declared but never reached.)
  * By fold shape: **18 are `f(k+1) = f(k) + g(k)`** (a Σ), **2 are `f(k+1) = f(k) * g(k)`** (a Π),
    **25 are general folds**, 2 are not actually recursive.
  * Crossing the two: **16 of the 38 live ones are mechanically respellable** (14 Σ + 2 Π).
    **22 are not.**

  ⚠⚠ **SO RECURSION CANNOT BE BANNED.**  The 22 are iterated function application — each step's
  input is the previous step's output — and `Σ`/`Π` accumulate only with `+`/`*`.  They include the
  RIPPLE-CARRY RECURRENCE `carryAt(k+1) = maj3(carryAt(k), bit(v,k), bit(u,k))` (in `50_Shor`,
  `80_CainXu2026`, `cuccaro`), the algorithm's own loops (`pyLoop1At`, `pyLoop2At`, `l3Outer`,
  `l3Round`, `lk1`, `lk4`), the measured-adder basis maps (`vCas`, `vFwd`, `vRevSeg`,
  `copyWindow`), and order finding (`ofIter`).  Ban recursion and every adder's spec becomes
  unstatable.

  ⚠ **AND FUEL CANNOT SIMPLY BE REPLACED BY `Nat.rec` EITHER, THOUGH IT LOOKS LIKE IT SHOULD.**
  All 47 recurse structurally on their FIRST argument, and `00_GRAMMAR.md` §5 says the intended
  semantics is `Nat.rec` on it — so a well-founded definition ought to be available.  It is not,
  because of a circularity: the recursion measure is the VALUE of argument 1, and that value is
  computed by `evalF` itself.  You would need `evalF` to define `evalF`'s termination.  (The
  parser compounds it by fusing the two clauses into one `iteCmp .eq n 0` fixpoint, which discards
  the structural information; keeping them separate is necessary but not sufficient.)

  ── WHAT THIS FILE DELIVERS ─────────────────────────────────────────────────
  §1  the migration theorem for the Σ class, on `xorN` — the most-duplicated live define in the
      corpus (7 declarations, 5 of them live).  Same value, and **the fuel bound loses its `k`**.
  §2  the vacuity witness: under-fuelled, the recursive spelling really does read `0`.

  ★ THE POINT OF §1 IS THE FUEL, NOT THE VALUE.  `xorN_value_at` (Corpus/Rail) already gives the
  recursive spelling's value — at fuel **`F + (k+1)`**.  The Σ spelling below is proved at fuel
  **`F + 1`**, with no `k` anywhere.  That is the whole benefit of the migration, stated as a
  theorem rather than asserted.
-/
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Verifier.ProofGate

import FormalRV.QParamSpec.ExprLemmas
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.RecursiveFuel

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail

/-! ## §0.  `xorNN` AS A FOLD — the shape a `Σ` denotes. -/

theorem xorNN_eq_foldl (x y : Nat) : ∀ k : Nat,
    xorNN k x y
      = (List.range k).foldl (fun acc j => acc + Nat.xor (bitN x j) (bitN y j) * 2 ^ j) 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      show xorNN k x y + Nat.xor (bitN x k) (bitN y k) * 2 ^ k = _
      rw [ih, List.range_succ, List.foldl_append]
      rfl

/-! ## §1.  ★★★★★★★ THE MIGRATION — the `Σ` spelling, and its fuel bound has no `k`.

`Σ j < k . (bit(x,j) ⊕ bit(y,j)) * 2^j` is the fuel-free respelling of

    define xorN(0, x, y)   = 0
    define xorN(k+1, x, y) = xorN(k, x, y) + ((bit(x, k) ⊕ bit(y, k)) * 2^k)

⚠ It is not fuel-FREE in the absolute sense — the `bit` calls inside cost one level.  What it is
free of is **fuel that grows with `k`**, and that is the property a row needs: the bound below is
`F + 1` for every `k`, where the recursive spelling's is `F + (k + 1)`. -/

/-! ### context helpers — a bound loop variable does not disturb the other names. -/

theorem lookupVar_withVar_self (c : Ctx) (v : String) (z : ℂ) :
    (c.withVar v z).lookupVar v = z := by
  simp [Ctx.withVar, Ctx.lookupVar]

/-- the `Σ` spelling, as an `SExpr`. -/
def xorNSigma : SExpr :=
  SExpr.sum "j" (SExpr.var "k")
    (SExpr.mul
      (SExpr.xor (SExpr.app "bit" [SExpr.var "x", SExpr.var "j"])
                 (SExpr.app "bit" [SExpr.var "y", SExpr.var "j"]))
      (SExpr.pow (SExpr.lit 2) (SExpr.var "j")))

/-- ★★★★★★★ **THE `Σ` SPELLING IS `xorNN`, AT FUEL `F + 1`, FOR EVERY `k`.**

Compare `BasisRail.xorN_value_at`, which proves the SAME value for the recursive spelling at fuel
`F + (k + 1)`.  Same function, and the `k` is gone from the bound — so a row citing this spelling
carries no hidden bound inside a numeral, and cannot silently read `= 0` past its fuel. -/
theorem xorNSigma_value (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (SExpr.var "e") (SExpr.var "k"))
                                 (SExpr.lit 2) }))
    (F : Nat) (c : Ctx) (k x y : Nat)
    (hk : c.lookupVar "k" = (k : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ))
    (hy : c.lookupVar "y" = (y : ℂ)) :
    SExpr.evalF de (F + 1) c xorNSigma = ((xorNN k x y : Nat) : ℂ) := by
  rw [xorNN_eq_foldl x y k]
  refine valN_sum de (F + 1) c "j" (SExpr.var "k") _ k
    (fun j => Nat.xor (bitN x j) (bitN y j) * 2 ^ j)
    (valN_var de (F + 1) c "k" k hk) ?_
  intro j _hj
  -- the body, at the extended context
  have hxj : SExpr.evalF de F (c.withVar "j" ((j : Nat) : ℂ)) (SExpr.var "x") = (x : ℂ) :=
    valN_var de F _ "x" x (by rw [lookupVar_withVar_ne' c "j" "x" _ (by decide)]; exact hx)
  have hyj : SExpr.evalF de F (c.withVar "j" ((j : Nat) : ℂ)) (SExpr.var "y") = (y : ℂ) :=
    valN_var de F _ "y" y (by rw [lookupVar_withVar_ne' c "j" "y" _ (by decide)]; exact hy)
  have hjj : SExpr.evalF de F (c.withVar "j" ((j : Nat) : ℂ)) (SExpr.var "j") = (j : ℂ) :=
    valN_var de F _ "j" j (lookupVar_withVar_self c "j" _)
  have hjj' : SExpr.evalF de (F + 1) (c.withVar "j" ((j : Nat) : ℂ)) (SExpr.var "j") = (j : ℂ) :=
    valN_var de (F + 1) _ "j" j (lookupVar_withVar_self c "j" _)
  refine valN_mul de (F + 1) _ _ _ (Nat.xor (bitN x j) (bitN y j)) (2 ^ j) ?_ ?_
  · exact valN_xor de (F + 1) _ _ _ (bitN x j) (bitN y j)
      (bit_value_gen de hlkB F _ _ _ x j hxj hjj)
      (bit_value_gen de hlkB F _ _ _ y j hyj hjj)
  · exact valN_pow de (F + 1) _ _ _ 2 j (valN_lit de (F + 1) _ 2) hjj'

/-! ## §2.  ⚠⚠⚠ THE VACUITY IS REAL — the under-fuelled recursive spelling reads `0`.

This is the defect `QParamSpec/Corpus/Small/Proof.lean` §7 recorded for `92_PauliLoop` /
`93_PauliCond` (since respelled there, but `xorN` remains live in `cuccaro`, `powerproduct`,
`gidney`, `80_CainXu2026` and `50_Shor`).  A row whose `ensures` cites a recursive define and whose
consumers pass `fuel := 64` is TRUE ONLY FOR `k < 64` — a hidden bound inside a numeral. -/

/-- ★★★ **AT ZERO FUEL EVERY `define` CALL IS `0`** — whatever it denotes, whatever its arguments.
This is the arm that makes `evalF` total, and it is also the vacuity. -/
theorem app_at_zero_fuel_is_zero (de : DefEnv) (c : Ctx) (nm : String) (args : List SExpr) :
    SExpr.evalF de 0 c (SExpr.app nm args) = 0 := by rw [SExpr.evalF]

/-- ★★★ …and the value it should have had is not `0`, so the two genuinely differ.  `3 ⊕ 1 = 2`. -/
theorem the_under_fuelled_value_is_wrong :
    SExpr.evalF ([] : DefEnv) 0 (default : Ctx)
        (SExpr.app "xorN" [SExpr.lit 5, SExpr.lit 3, SExpr.lit 1]) = 0
    ∧ xorNN 5 3 1 = 2 := by
  refine ⟨by rw [SExpr.evalF], ?_⟩
  decide

/-- ★ **THE CONTRAST, IN ONE STATEMENT.**  The `Σ` spelling's fuel bound is `F + 1` at EVERY `k`
(§1); the recursive spelling is `0` whenever the fuel runs out (§2).  A row that migrates therefore
loses a hypothesis it could never discharge uniformly in `k`. -/
theorem sigma_spelling_has_no_k_in_its_fuel_bound (de : DefEnv)
    (hlkB : de.find? (fun p => p.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (SExpr.var "e") (SExpr.var "k"))
                                 (SExpr.lit 2) }))
    (F : Nat) (c : Ctx) (x y : Nat)
    (hx : c.lookupVar "x" = (x : ℂ)) (hy : c.lookupVar "y" = (y : ℂ)) :
    ∀ k : Nat, c.lookupVar "k" = (k : ℂ) →
      SExpr.evalF de (F + 1) c xorNSigma = ((xorNN k x y : Nat) : ℂ) :=
  fun k hk => xorNSigma_value de hlkB F c k x y hk hx hy

/-! ## §3.  THE MIGRATION LIST — the 16 live defines this applies to.

Σ class (14 live): `xorN` (`cuccaro`, `powerproduct`, `gidney`, `80_CainXu2026`, `50_Shor`),
`xorLow` (`60_GE2021`, `40_Lookup`), `andN` (`gidney`, `80_CainXu2026`), `bitAnd` and `bitXor`
(`70_Gidney2025`), `winSum` (`windowed`), `zeroBits` (`20_Grover`), `revBits` (`50_Shor`).

Π class (2 live): `isSubmask` (`70_Gidney2025`) — ALREADY DONE, and by the best possible route:
`60_GE2021.prog` independently spells the same function as `Π j < k . (…)`, and
`Audit/Gidney2025/Semantic/SubmaskIsPowerProduct.subProd_eq_ppProd` proves the two equal.  Also
`andPrefix` (`unarylookup`).

⚠ NOT in the class, and each for a real reason: `djF` folds with `⊕` (a parity, so it needs
restructuring as `(Σ …) % 2`, not a `+`→`Σ` swap), `anyRowBit` folds with `max`, `subMul` squares.
My first pass called those three respellable by inspection; the machine classification says
otherwise, and the machine is right.

⚠ **A `.prog` EDIT OBLIGES RE-EMITTING ITS `.qppm`**, and `Corpus/Small/Proof.lean` §7 records the
emitter segfaulting against a half-refactored `QParamPPM/File.lean`.  Check that before touching
any artifact; the equivalence theorems here are safe regardless, because they touch nothing. -/

#verify_clean FormalRV.Audit.RecursiveFuel.xorNN_eq_foldl
#verify_clean FormalRV.Audit.RecursiveFuel.xorNSigma_value
#verify_clean FormalRV.Audit.RecursiveFuel.app_at_zero_fuel_is_zero
#verify_clean FormalRV.Audit.RecursiveFuel.the_under_fuelled_value_is_wrong
#verify_clean FormalRV.Audit.RecursiveFuel.sigma_spelling_has_no_k_in_its_fuel_bound

end FormalRV.Audit.RecursiveFuel
