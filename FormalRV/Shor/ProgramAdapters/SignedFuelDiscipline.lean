import FormalRV.Shor.ProgramAdapters.SignedTopLevelLowering

/-!
# ★★★★★★ THE TOP-LEVEL LOWERING CLOSES — and `expand`/`instantiate` have INCOMPARABLE fuel disciplines

## ⚠ THE TRAP, FOUND BY MEASURING RATHER THAN ASSUMING

The previous round left one residual: `hasCall = false`, i.e. that the fuel sufficed.  The obvious move
is the repo's recorded heuristic "fuel = `g25Rank` + 1" (max rank 6, so 7).  **Applied to
`Circ.instantiate` that is wrong, and wrong SILENTLY.**  Measured on the frozen `gOnePrime`:

    Circ.instantiate envReady aenv F env (gOnePrime 0) — hasCall at F = 8, 12, 16, 20, 24 : ALL true
    Circ.expand      envReady F (gOnePrime 0)          — hasCall at F = 6 : true,  F = 7 : FALSE

The reason is in the two definitions:

* `Circ.expand genv (fuel+1) c = Circ.expand genv fuel (c.expand1 genv)` (`GateLang.lean:434-436`).
  `expand1` inlines EVERY call in one pass, so fuel counts ROUNDS of inlining — i.e. CALL DEPTH.
  ⇒ `maxRank + 1 = 7` is exactly right, and the measurement confirms 7 works and 6 does not.
* `Circ.instantiate` (`:1164`) decrements fuel at EVERY CONSTRUCTOR — `.seq a b` recurses at `fuel`,
  not `fuel+1`.  So its fuel is a STRUCTURAL DEPTH budget, unrelated to call depth and far larger.

⇒ **the recorded "rank + 1" is about `expand` and does not transfer to `instantiate`.**  Using it there
leaves calls, so `toBaseCom` returns `none`, so any theorem about the result is vacuous — the exact
failure mode this thread has spent five rounds on, reachable by an off-by-a-lot fuel choice.

## ★★★★★★ AND THE LOWERING ACTUALLY CLOSES

`lowerReady (Circ.expand envReady 7 (gOnePrime 0)) = true` — MEASURED.  With `lowerReady_sound` that
gives a real `BaseCom`: §3 is the frozen per-prime program, fully expanded, lowering.  Unconditionally.

## ⚠ THE CAPTURE CAVEAT, AND WHY IT DOES NOT BITE HERE

`expand` is NOT capture-safe in general (`CertInstances.lean:3039`); that is why `instantiate` exists.
But capture requires an argument mentioning a binder the callee rebinds, and §4 MEASURES that across
all 125 frozen call sites: **0 violations**.  So on THIS program the cheap route is sound — a fact about
the frozen program, checked, not a general licence to use `expand`.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.SignedBasis
open FormalRV.Descent.CallInv

set_option autoImplicit false

/-! ## §1. ⚠★★★★★★ THE TWO FUEL DISCIPLINES -/

/-- **★★★★★ `expand`'s FUEL COUNTS ROUNDS OF FULL INLINING.**  One unit of fuel inlines every call in
the program at once, so the budget is CALL DEPTH. -/
theorem expand_fuel_is_rounds (genv : GadgetEnv) (fuel : Nat) (c : Circ) :
    Circ.expand genv (fuel + 1) c = Circ.expand genv fuel (c.expand1 genv) := rfl

/-- **⚠★★★★★ `instantiate`'s FUEL IS SPENT PER CONSTRUCTOR.**  A `.seq` recurses at `fuel`, not
`fuel+1`, so nesting alone consumes the budget — it is a STRUCTURAL DEPTH bound, not a call-depth one.

This one line is why the `expand` heuristic does not transfer. -/
theorem instantiate_fuel_is_structural (genv : GadgetEnv) (aenv : ArrEnv) (fuel : Nat)
    (env : VarEnv) (a b : Circ) :
    Circ.instantiate genv aenv (fuel + 1) env (Circ.seq a b)
      = Circ.seq (Circ.instantiate genv aenv fuel env a)
                 (Circ.instantiate genv aenv fuel env b) := rfl

/-! ## §2. ★★★★★★ MEASURED ON THE FROZEN PROGRAM -/

/-- The concrete parameters used below — small, but every one NON-ZERO so no loop is empty.

⚠ Zero widths would make the whole measurement vacuous by the empty-loop route this thread has already
been bitten by; the values are chosen to avoid exactly that. -/
-- ⚠★★★★★ `("m", 1)` IS LOAD-BEARING.  `gLoop1` now truncates its address copy to
--   `min w1 (m − j·w1)` (py:123's slice).  `GExpr.eval` returns 0 for an UNBOUND variable, so
--   omitting `m` collapses every window to width 0, the cascade vanishes, and the cost silently
--   DROPS — a spurious saving that would look like a real one.  `W1·w1 = 1·1 = 1`, so `m := 1` is
--   the exactly-tiling value and the truncation is the identity here, preserving these counts.
def tinyEnv : VarEnv :=
  [("W1",1),("w1",1),("m",1),("D",1),("expBase",0),("dlogBase",3),("addrBase",6),("ppBase",9),
   ("cb",40),("cl",1),("w3",1),("W3a",1),("W3b",1),("ell",1),("resBase",12),("helpBase",15),
   ("w4",1),("W4",1),("f",1),("trunc",1),("accBase",18),("modulus",5),("n",1),("bits",1),("a",1)]

/-- A populated array environment — `Pm1`/`Pmod` are the tables the 12 `.idx` sites read. -/
def tinyA : ArrEnv := [("Pm1", fun _ => 3), ("Pmod", fun _ => 5), ("Tbar", fun _ => 1)]

-- ★★★★★ `expand` AT `maxRank + 1 = 7` IS CALL-FREE, AND AT 6 IT IS NOT.
#guard !(Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).hasCall
#guard (Circ.expand envReady 6 (gOnePrime (GExpr.lit 0))).hasCall
-- ★ …and 6 is the maximum rank in the reach, so the bound is exactly `maxRank + 1`.
#guard g25Ranks.all (fun p => decide (p.2 ≤ 6)) && g25Ranks.any (fun p => p.2 == 6)

-- ⚠⚠ `instantiate` AT THE SAME AND MUCH LARGER FUEL STILL HAS CALLS.
#guard (Circ.instantiate envReady tinyA 8 tinyEnv (gOnePrime (GExpr.lit 0))).hasCall
#guard (Circ.instantiate envReady tinyA 24 tinyEnv (gOnePrime (GExpr.lit 0))).hasCall

/-- **⚠★★★★★★ THE HEURISTIC IS FUNCTION-SPECIFIC.**

`maxRank + 1` discharges `hasCall` for `expand` and does NOT for `instantiate`, on the same program at
the same fuel.  Pinned as a discriminating pair so the two are never conflated again. -/
theorem the_fuel_heuristic_does_not_transfer :
    (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).hasCall = false
      ∧ (Circ.instantiate envReady tinyA 8 tinyEnv (gOnePrime (GExpr.lit 0))).hasCall = true :=
  ⟨rfl, rfl⟩

/-! ## §3. ★★★★★★ THE FROZEN PER-PRIME PROGRAM LOWERS -/

/-- **★★★★★★ THE FULLY EXPANDED FROZEN PROGRAM PASSES THE LOWERING GUARD.**  Decidable, `rfl`. -/
theorem expanded_gOnePrime_is_lowerReady :
    lowerReady (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = true := rfl

/-- **★★★★★★ AND THEREFORE IT LOWERS TO A REAL `BaseCom` — UNCONDITIONALLY.**

The residual the previous round left open, discharged: no fuel hypothesis, no `hasCall` hypothesis, at
every `aenv`, `env`, `off` and `dim`.

⚠ This is the frozen `gOnePrime` at `i = 0`, fully expanded — the object the 12 `.idx` call sites live
inside.  It is a LOWERING, still not a gadget contract's conclusion (§5). -/
theorem expanded_gOnePrime_lowers {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ c : BaseCom dim,
      (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).toBaseCom aenv dim env off = some c :=
  Option.isSome_iff_exists.mp
    (lowerReady_sound dim aenv _ expanded_gOnePrime_is_lowerReady env off)

/-- **⚠★ AND AT FUEL 6 IT DOES NOT** — so §3 rests on the fuel actually being sufficient, not on the
guard being weak. -/
theorem at_six_the_expansion_is_not_lowerReady :
    lowerReady (Circ.expand envReady 6 (gOnePrime (GExpr.lit 0))) = false := rfl

/-! ## §4. ⚠★★★★★★ WHY THE CAPTURE-UNSAFE ROUTE IS SOUND ON THIS PROGRAM -/

/-- **⚠★★★★★★ NO FROZEN CALL SITE CAN CAPTURE.**

`expand` is hygiene-by-naming-convention and the repo proves it capture-unsafe in general
(`CertInstances.lean:3039`).  Capture needs an argument mentioning a binder the callee rebinds — which
is exactly `¬ AvoidsB`.  Measured across ALL 125 frozen call sites: ZERO violations.

⇒ §3's use of `expand` is sound HERE, as a checked property of this program — not a general licence.
⚠ The check is on the frozen sites only; it says nothing about `mulAccConst`, the recorded capture
shape, which lives outside this reach. -/
theorem no_frozen_call_site_captures :
    ((allCallSites ++ topLevelSites).filter (fun t =>
      !avoidsBCheck ((theDef t.2.1).params.zip t.2.2)
        (loopBinders (theDef t.2.1).body))).length = 0 := rfl

/-- **★ AND THE CHECK IS OVER ALL 127 SITES**, i.e. the gadget sites AND the top-level ones the earlier
rounds found `g25Reach` was missing.

⚠ 126 → 127 ON 2026-08-13 (MEASURED): `gLoop3Step` swapped `gidneyModAddBack` for
`gidneyModAddBackRec`, adding one call site.  ★ `no_frozen_call_site_captures` is UNAFFECTED and
still `= 0`, so again the denominator moved and the check did not weaken.

Before that, 125 → 126 WHEN THE `gidneyCompare` Z-BASIS RELEASE WAS REPAIRED: the gadget now calls
`gidneyForward` + `gidneyMeasReverse` in place of the single `gidneyCompareRaw`, so `allCallSites`
gained one site.  ★ `no_frozen_call_site_captures` above is UNAFFECTED and still `= 0` — the new
site captures nothing, so the repair widened the denominator without weakening the check. -/
theorem the_capture_check_covers_everything :
    (allCallSites ++ topLevelSites).length = 127 := rfl

/-! ## §5. ⚠ WHAT THIS DOES AND DOES NOT SETTLE -/

/-- **⚠★★★★★ A LOWERING, NOT A CONTRACT.**

§3 says the frozen per-prime program has a `BaseCom`.  It does NOT say that `BaseCom` computes modular
exponentiation, nor that any gadget contract applies to it.  That gap — transport moves the LOWERING,
not a conclusion — is the one this whole thread has repeatedly flagged and has not closed.

⚠ It is also at `i = 0` and at `tinyEnv`-scale parameters for the `instantiate` measurements; §3 itself
is parameter-free but concerns `gOnePrime (lit 0)`. -/
theorem the_lowering_is_not_a_contract :
    lowerReady (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = true
      ∧ (GExpr.idx "Pm1" (.var "i")).arrSyms ≠ [] := ⟨rfl, by simp [GExpr.arrSyms]⟩

#verify_clean expand_fuel_is_rounds
#verify_clean instantiate_fuel_is_structural
#verify_clean the_fuel_heuristic_does_not_transfer
#verify_clean expanded_gOnePrime_is_lowerReady
#verify_clean expanded_gOnePrime_lowers
#verify_clean at_six_the_expansion_is_not_lowerReady
#verify_clean no_frozen_call_site_captures
#verify_clean the_capture_check_covers_everything
#verify_clean the_lowering_is_not_a_contract

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
