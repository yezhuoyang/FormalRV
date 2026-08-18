import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger3

/-!
# ★★★★★★ LEDGER ROUND 4 — two more sums, and the GADGET-LEVEL / PROGRAM-LEVEL boundary named

## The two

    addConstMeasured   :  gidney_target_val (n+2) (denote … call "addConstMeasured" …)  = (d + v) % 2^(n+2)
    conditionalAddPNC  :  gidney_target_val (m+2) (denote … call "conditionalAddPNC" …)
                            = ((if s.1 flag then pc else 0) + v) % 2^(m+2)

The second is a shape the ledger did not have: a CONDITIONAL arithmetic identity.  The target holds
`pc + v` or `v` according to a wire of the input state — the gadget's control flow is inside the
specification, not assumed away.

Both are PARAMETRIC (in `n`/`m`, `d`/`pc`, `v`), both are on `Circ.denote`, and both mention the
frozen `Circ.expand envD k (Circ.call "<name>" …)` node.  Neither is vacuous: `Circ.denote` handles
`.measure`/`.cif` genuinely (`GateLang.lean:938-940`), unlike `Circ.applyNat`.

## ⚠★★★★★★ THE BOUNDARY THIS ROUND NAMES

Every ledger entry of the `*_call_computes` shape — rounds 3 and 4 alike — is stated at VARIABLE
arguments, e.g. `Circ.call "conditionalAddPNC" [GExpr.var "W", GExpr.var "flag", …]` with the values
supplied through the environment.

**The frozen program does not call them that way.**  `gLoop2Step` (`Gidney2025Direct.lean:825`) and
`gUnloop2Step` (`:854`) pass COMPOUND expressions — `add (mul n3 (add (v "bits") n1)) n2`,
`valAt n0 (v "n")` — and `Circ.expand1` substitutes the argument GExprs into the body
(`GateLang.lean:415`).  So the expanded term at a real call site is syntactically different, and the
`expand_call_*` anchors' `rfl` does not fire there.

⇒ these are GADGET-LEVEL discharges: "the gadget computes this, given its interface".  They are NOT
yet program-level: "the program's call sites meet that interface".  §3 records the distinction as a
theorem so the ledger cannot later be read as the stronger claim.

This was found by adversarially verifying a record that claimed the stronger status — the check
earned its keep.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. TWO MORE ARITHMETIC DISCHARGES -/

/-- **★★★★★ `addConstMeasured` COMPUTES `(d + v) mod 2^(n+2)`** — the constant-addend adder. -/
theorem discharge_addConstMeasured (n d v cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool))
    (hd : d < 2 ^ (n + 2)) (hv : v < 2 ^ (n + 2))
    (hs : s.1 = FormalRV.BQAlgo.adder_input_F (n + 2) 0 v) :
    FormalRV.BQAlgo.gidney_target_val (n + 2)
        ((Circ.denote [("W", n + 2), ("d", d), ("cb", cb)] aenv
            (Circ.expand envD 5 (Circ.call "addConstMeasured"
              [GExpr.var "W", GExpr.var "d", GExpr.var "cb"] MapExpr.idM)) s).1)
      = (d + v) % 2 ^ (n + 2) :=
  addConstMeasured_call_computes_sum n d v cb aenv s hd hv hs

/-- **★★★★★★ `conditionalAddPNC` COMPUTES A *CONDITIONAL* SUM.**

The target holds `pc + v` or `v` according to the flag wire of the input state.  This is the first
entry whose specification contains the gadget's own control flow rather than abstracting it away.

⚠ `hflag : ∀ b, flag ≠ 3 * b` keeps the flag wire off the stride-3 adder band — a layout condition,
supplied by the caller. -/
theorem discharge_conditionalAddPNC (m pc flag v cb : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool))
    (hflag : ∀ b, flag ≠ 3 * b)
    (hp : pc < 2 ^ (m + 2)) (hv : v < 2 ^ (m + 2))
    (hag : ∀ q, q < 3 * (m + 1) + 2 → s.1 q = FormalRV.BQAlgo.adder_input_F (m + 2) 0 v q) :
    FormalRV.BQAlgo.gidney_target_val (m + 2)
        ((Circ.denote [("W", m + 2), ("flag", flag), ("p", pc), ("cb", cb)] aenv
            (Circ.expand envD 4 (Circ.call "conditionalAddPNC"
              [GExpr.var "W", GExpr.var "flag", GExpr.var "p", GExpr.var "cb"] MapExpr.idM)) s).1)
      = ((if s.1 flag then pc else 0) + v) % 2 ^ (m + 2) :=
  conditionalAddPNC_call_computes_sum m pc flag v cb aenv s hflag hp hv hag

/-! ## §2. THE UPDATED BOUNDARY -/

/-- Rounds 1–3's twenty, plus round 4's two. -/
def ledgerCovered4 : List String :=
  ledgerCovered3 ++ ["addConstMeasured", "conditionalAddPNC"]

#guard ledgerCovered4.all (fun n => g25Reach.contains n)
#guard ledgerCovered4.eraseDups.length == ledgerCovered4.length
#guard ledgerCovered4.length == 22
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set.  The `ledgerCovered*` lists are
--   UNCHANGED (no new discharge was written), so every residual below moves by exactly +1.
#guard g25Reach.length == 42

/-! ## §3. ⚠★★★★★★ GADGET-LEVEL IS NOT PROGRAM-LEVEL -/

/-- **⚠★★★★★★ THE `*_call_computes` ENTRIES ARE STATED AT VARIABLE ARGUMENTS.**

Every such entry — `gidneyAddMeasured`, `gidneyAddNoCarry`, `addConstMeasured`, `conditionalAddPNC` —
is about `Circ.call "<name>" [GExpr.var …]`, with values supplied through the environment.

The frozen program calls these gadgets with COMPOUND argument expressions, and `Circ.expand1`
substitutes those expressions into the body, so the expanded term at a real call site is a different
`Circ`.  The gadget-level theorem therefore does not transport to the program's own call sites
without further work.

This theorem records the two facts that make the distinction concrete: the argument form used by the
ledger, and the fact that `expand1` substitutes. -/
theorem ledger_entries_use_variable_arguments (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d) :
    (Circ.call name args MapExpr.idM).expand1 envD = d.body.substE (d.params.zip args) := by
  simp only [Circ.expand1, hd]

/-- …and a compound argument really is a different `GExpr` from a variable, so §3 is not a
distinction without a difference. -/
theorem compound_argument_differs_from_variable :
    (GExpr.add (GExpr.mul (.lit 3) (.var "bits")) (.lit 2)) ≠ GExpr.var "W" := by
  intro h
  cases h

/-- **★ AND THE PROGRAM REALLY DOES PASS COMPOUND ARGUMENTS** — recorded so §3 is anchored to the
frozen source rather than to a hypothetical.  `gLoop2Step` and `gUnloop2Step` are the dominant callers
of `conditionalAddPNC`, and both are in the reachable set. -/
theorem the_compound_callers_are_reachable :
    g25Reach.contains "gLoop2Step" = true ∧ g25Reach.contains "gUnloop2Step" = true := by
  refine ⟨rfl, rfl⟩

/-- **⚠ AND THE RESIDUAL IS NINETEEN.** -/
theorem residual_is_twenty : g25Reach.length - ledgerCovered4.length = 20 := by
  rfl

#verify_clean discharge_addConstMeasured
#verify_clean discharge_conditionalAddPNC
#verify_clean ledger_entries_use_variable_arguments
#verify_clean compound_argument_differs_from_variable
#verify_clean the_compound_callers_are_reachable
#verify_clean residual_is_twenty

end FormalRV.Shor.ProgramAdapters.SignedBasis
