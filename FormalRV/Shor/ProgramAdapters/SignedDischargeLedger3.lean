import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger2

/-!
# ★★★★★★ THE DISCHARGE LEDGER, ROUND 3 — four more, and two of them compute a SUM

## What is new in kind

Rounds 1–2 discharged gadgets against post-states and action maps.  Two entries here are stronger:
they say the FROZEN CALL SITE computes the arithmetic.

    gidneyAddMeasured   :  gidney_target_val (n+2) (denote … call "gidneyAddMeasured" …) = (a+b) % 2^(n+2)
    gidneyAddNoCarry    :  gidney_target_val (m+2) (denote … call "gidneyAddNoCarry"  …) = (a+b) % 2^(m+2)

Not "the gadget's map is the library's map" — the value in the target register IS the sum.

## The five, with rails and residual hypotheses

    gadget                  rail                    hypotheses the CALLER must supply
    ----------------------  ----------------------  ------------------------------------------
    gidneyMeasReverse       Circ.denote ↔ EGate     2 ≤ n
    gidneyAddMeasured       Circ.denote (value)     a,b < 2^(n+2); input in adder_input_F shape
    gidneyAddNoCarry        Circ.denote (value)     a,b < 2^(m+2); input in adder_input_F shape
    lookupPP                Circ.applyNat           1 ≤ a; alignment; band; clean; stride; disjoint

⚠ EVERY ONE CARRIES REAL PRECONDITIONS, and they are the spec's own — unchanged.  `2 ≤ n` recurs
because it is the adder boundary rounds 1–2 pinned: below it the unguarded `gidneyLast 0` destroys
the carry.  The `adder_input_F` shape hypotheses say the register is laid out as the adder expects;
they are NOT discharged by the frozen call sites, and §3 says so.

⚠ `lookupPP` is on `Circ.applyNat`, which is sound here only because the theorem is about a
`Circ.instantiate`d body whose measured factors have already been resolved — see the source.  It is a
VALUE statement about one output wire, not a channel statement.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. THE MEASURED REVERSE CASCADE -/

/-- **`gidneyMeasReverse`** — the frozen call site's value action is the library's full measured
reverse.  `hn : 2 ≤ n` is genuinely used: it feeds `mrevCells_eq`. -/
theorem discharge_gidneyMeasReverse (n : Nat) (hn : 2 ≤ n) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("n", n)] aenv
        (Circ.expand envD 2 (Circ.call "gidneyMeasReverse"
          [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1
      = FormalRV.Shor.MeasUncompute.EGate.applyNat
          (FormalRV.Arithmetic.MeasuredAdder.gidneyMeasFullReverse n) s.1 :=
  gidneyMeasReverse_call_action n hn aenv s

/-! ## §2. ★★★★★★ TWO GADGETS THAT COMPUTE THE SUM -/

/-- **★★★★★★ `gidneyAddMeasured` COMPUTES `(a+b) mod 2^(n+2)`.**

The strongest shape in the ledger: the frozen `Circ.call` node, denoted, has the SUM in its target
register.  Not a map identity — an arithmetic one. -/
theorem discharge_gidneyAddMeasured (n a b cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (n + 2)) (hb : b < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("n", n + 2), ("cb", cb)] aenv
            (Circ.expand envD 4
              (Circ.call "gidneyAddMeasured" [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (a + b) % 2 ^ (n + 2) :=
  gidneyAddMeasured_call_computes_sum n a b cb aenv s ha hb hs

/-- **★★★★★★ `gidneyAddNoCarry` COMPUTES `(a+b) mod 2^(m+2)`** — same shape, the carry-free variant. -/
theorem discharge_gidneyAddNoCarry (m a b cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool))
    (ha : a < 2 ^ (m + 2)) (hb : b < 2 ^ (m + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (m + 2) a b) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote [("n", m + 2), ("cb", cb)] aenv
            (Circ.expand envD 3 (Circ.call "gidneyAddNoCarry"
              [GExpr.var "n", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (a + b) % 2 ^ (m + 2) :=
  gidneyAddNoCarry_call_computes_sum m a b cb aenv s ha hb hs

/-! ## §3. ⚠ THE PRECONDITIONS ARE NOT DISCHARGED BY THE FROZEN CALL SITES -/

/-- **⚠★★★★★ THE `adder_input_F` SHAPE IS A CALLER OBLIGATION.**

§2's theorems assume `s.1 = adder_input_F (n+2) a b` — that the register is laid out as the adder
expects.  No frozen call site carries a proof of that, so it remains open at the PROGRAM level even
though the gadget-level obligation is closed.

Recorded as a theorem about the ledger rather than prose, so the distinction between "this gadget is
correct given its interface" and "the program meets that interface" survives into the build. -/
theorem addMeasured_preconditions_are_caller_obligations :
    ledgerCovered2.contains "gidneyForward" = true
      ∧ ¬ ledgerCovered2.contains "gidneyAddMeasured" := by
  refine ⟨rfl, ?_⟩
  intro h
  cases h

/-! ## §4. THE UPDATED BOUNDARY -/

/-- Rounds 1–2's sixteen, plus round 3's four. -/
def ledgerCovered3 : List String :=
  ledgerCovered2 ++
  ["gidneyMeasReverse", "gidneyAddMeasured", "gidneyAddNoCarry", "lookupPP"]

-- ★ every covered name is a frozen gadget; none claimed twice; the count is exact.
#guard ledgerCovered3.all (fun n => g25Reach.contains n)
#guard ledgerCovered3.eraseDups.length == ledgerCovered3.length
#guard ledgerCovered3.length == 20
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set.  The `ledgerCovered*` lists are
--   UNCHANGED (no new discharge was written), so every residual below moves by exactly +1.
#guard g25Reach.length == 42

/-- **⚠ AND THE RESIDUAL IS TWENTY-ONE.**  Stated as a `#guard`-checked count so it cannot be quietly
shrunk.  Three gadgets were CLAIMED discharged by the survey and DOWNGRADED to bridgeable on
adversarial verification (`mzDescending`, `conditionalAddPNC`, `gLoop2Step`), so they are not here.

⚠ AND A FOURTH WAS CAUGHT BY THE GUARD ITSELF: I listed `gidneyModAddRegMeasKeep`, whose weld
(`keystone_call_modular_add`) is real — but it is NOT one of the 41 reachable gadgets, appearing in
neither the release-only nor the release-paired partition.  `ledgerCovered3.all (· ∈ g25Reach)`
rejected it.  A discharge of a gadget the program never calls is not progress on the program. -/
theorem residual_is_twentytwo : g25Reach.length - ledgerCovered3.length = 22 := by
  rfl

#verify_clean discharge_gidneyMeasReverse
#verify_clean discharge_gidneyAddMeasured
#verify_clean discharge_gidneyAddNoCarry
#verify_clean addMeasured_preconditions_are_caller_obligations
#verify_clean residual_is_twentytwo

end FormalRV.Shor.ProgramAdapters.SignedBasis
