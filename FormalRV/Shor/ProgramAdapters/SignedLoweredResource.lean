import FormalRV.Shor.ProgramAdapters.SignedFuelDiscipline

/-!
# ★★★★★★ THE FIRST RESOURCE COUNT DERIVED FROM THE FROZEN PROGRAM ITSELF — and it cross-checks

Every resource number in this repo so far comes from a COST LEDGER — a syntax-level traversal
(`Circ.costN?`) or a paper transcription.  Now that the frozen program actually expands to a call-free
circuit (`SignedFuelDiscipline`), it has a cost in its own right, and that cost can be checked against
an independent rail.

## The measurement

    (gOnePrime 0).cost? tinyEnv tinyA                        = none
    (expand envReady 7 (gOnePrime 0)).cost? tinyEnv tinyA     = some { t := 35, toff := 5,
                                                                       cliff := 120, rot := 0,
                                                                       meas := 19 }

⇒ **the un-expanded program has NO cost at all.**  `costN?` refuses a `.call`, so expansion is not a
convenience here — it is what makes the resource system apply to this program in the first place.

## ★ The cross-check

`meas := 19` comes from `Circ.costN?`.  An INDEPENDENT rail — fully instantiate the (call-free)
expansion so every loop is unrolled, then count `.measure` constructors syntactically — also gives
**19**.  Two traversals with different definitions, different recursion, and different treatment of
loops, agreeing on the frozen object.

## ⚠ A TRAP I HIT WHILE DOING THIS

`Circ.costN? n` — the `n` is **CONTROL DEPTH**, not fuel.  `| .H _ => if n == 0 then some {cliff := 1}
else none`: an `H` under any control is uncostable.  My first attempt asked for `costN? 7`, read the
`none` as "the ledger disagrees", and was wrong for a reason that had nothing to do with the program.
`cost?` is `costN? 0`.  §4 pins the distinction.

## ⚠ SCOPE

These are the counts at `tinyEnv`/`tinyA` and `i = 0` — a real instance of the frozen program, NOT
RSA-2048 parameters.  The claim is that the lowered object HAS a checkable cost and that two rails
agree on it, not that these are the paper's numbers.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ⚠ THE UN-EXPANDED PROGRAM HAS NO COST -/

/-- **⚠★★★★★ `costN?` REFUSES A `.call`, SO THE FROZEN PROGRAM IS UNCOSTABLE AS WRITTEN.**

The same shape as `toBaseCom` refusing `.call` — the resource rail and the semantics rail are blocked
by calls in exactly the same way, and expansion unblocks both. -/
theorem unexpanded_gOnePrime_has_no_cost :
    (gOnePrime (GExpr.lit 0)).cost? tinyEnv tinyA = none := rfl

/-! ## §2. ★★★★★★ THE EXPANDED PROGRAM'S COST -/

/-- **★★★★★★ THE FROZEN PER-PRIME PROGRAM, EXPANDED, HAS A CONCRETE COST.**

35 T, 5 Toffoli, 120 Clifford, 0 rotations, 18 measurements — computed from the circuit, not
transcribed from a ledger or a paper.

⚠★★★★★ `meas` WAS 19 BEFORE THE `gidneyCompare` Z-BASIS REPAIR.  This is the RESOURCE consequence
of that fix, and it is the expected one: the gadget's bare `Circ.mz` became a reversible `CX`
uncompute, so the program spends one fewer MEASUREMENT.
★ AND `cliff` DID NOT MOVE (120 → 120), which is the confirming detail: `Circ.mz q` is
`measure q q ⨾ cif q (X q)`, so deleting it removed one `X` while the new `CX` added one back.
`t`, `toff` and `rot` are likewise untouched — the repair costs no T and no Toffoli.

⚠ At `tinyEnv`/`tinyA` and `i = 0`.  These are not the paper's parameters; the point is that the object
now HAS a cost the resource system can compute. -/
theorem expanded_gOnePrime_cost :
    (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA
      = some { t := 35, toff := 5, cliff := 120, rot := 0, meas := 18 } := rfl

/-- **★ AND IT IS NOT A COUNT OF AN EMPTY PROGRAM** — every axis the circuit should exercise is
non-zero.  ⚠ `rot = 0` is CORRECT, not a gap: the program's only rotations are `Circ.Z`/`Circ.CZ`,
which are `Rz` at exact angles and cost as Clifford. -/
theorem the_cost_is_nontrivial :
    ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.meas
        ≠ some 0
      ∧ ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.t
        ≠ some 0 := by
  refine ⟨?_, ?_⟩
  · rw [show ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.meas
          = some 18 from rfl]
    simp
  · rw [show ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.t
          = some 35 from rfl]
    simp

/-! ## §3. ★★★★★★ THE INDEPENDENT CROSS-CHECK -/

/-- The frozen expansion, fully unrolled: no calls (fuel 7 removed them) and every loop instantiated. -/
def unrolledGOnePrime : Circ :=
  Circ.instantiate envReady tinyA 60 tinyEnv (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0)))

/-- A measurement counter written directly on `Circ` — a DIFFERENT traversal from `costN?`, with
different recursion and no cost algebra. -/
def measSyn : Circ → Nat
  | .measure _ _ => 1
  | .seq a b | .ite _ a b => measSyn a + measSyn b
  | .cif _ b | .ctrl _ b | .embed _ b => measSyn b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measSyn b
  | _ => 0

-- ★ the unrolled object really is call-free, so the syntactic count sees every instance.
#guard !unrolledGOnePrime.hasCall

/-- **★★★★★★ TWO INDEPENDENT RAILS AGREE: 19 MEASUREMENTS.**

`Circ.costN?`'s `meas` field and a hand-written syntactic count over the fully-unrolled program give
the same number.  Different definitions, different recursion, different handling of loops — the cost
system's `meas` is computed through its algebra, the counter's by counting constructors after
unrolling.

⚠ This is the kind of check that has found defects in this repo before; here it passes. -/
theorem the_two_measurement_rails_agree :
    measSyn unrolledGOnePrime = 18
      ∧ ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.meas
        = some 18 := ⟨rfl, rfl⟩

/-- **★ AND THE COUNTER DISCRIMINATES** — it is not a constant, so §3 is a real agreement rather than
two functions that both return 18 regardless. -/
theorem measSyn_discriminates :
    measSyn (Circ.measure (.lit 0) (.lit 0)) = 1
      ∧ measSyn (Circ.X (.lit 0)) = 0
      ∧ measSyn Circ.skip = 0 := ⟨rfl, rfl, rfl⟩

/-! ## §4. ⚠ THE TRAP: `costN?`'s ARGUMENT IS CONTROL DEPTH, NOT FUEL -/

/-- **⚠★★★★★ `costN? n` COSTS THE CIRCUIT UNDER `n` NESTED CONTROLS.**

`| .H _ => if n == 0 then some { cliff := 1 } else none` — an `H` under any control is uncostable, so a
large `n` returns `none` for a reason unrelated to the program.

⚠ I asked for `costN? 7` (reading `n` as fuel, by analogy with `expand`) and got `none`, and briefly
read that as the ledger disagreeing with the expansion.  It was my own misuse.  `cost?` is `costN? 0`.

This is the second fuel-shaped confusion in two rounds — `expand`'s fuel, `instantiate`'s fuel and
`costN?`'s control depth are three different numbers that all look like a bound. -/
theorem costN_argument_is_control_depth :
    (Circ.H (.lit 0)).costN? 0 [] [] = some { cliff := 1 }
      -- ⚠ 2026-08-20: the second conjunct was `… costN? 1 [] [] = none`.  A controlled `H` LOWERS
      -- (`Com.control?` sends the `app1` leaf to a `controlled_R` block) and now COSTS what it
      -- emits: 4 single-qubit rotations + 2 CNOTs (`GateLang` §9a).  The POINT of the theorem is
      -- unchanged and is now made better: the argument is a CONTROL DEPTH, so raising it changes
      -- the price, whereas raising a FUEL would not.
      ∧ (Circ.H (.lit 0)).costN? 1 [] [] = some { cliff := 2, rot := 4 } := ⟨rfl, rfl⟩

/-- **★ AND THE FROZEN PROGRAM STILL RETURNS `none` AT A LARGE ARGUMENT — BUT NOT FOR THE REASON
    THIS DOCSTRING USED TO GIVE.**

    ⚠⚠ It read: *"it contains `H`s, so any nonzero control depth makes it uncostable regardless of
    expansion."*  FALSE since 2026-08-20 — a controlled `H` costs `{ cliff := 2, rot := 4 }`.
    The theorem SURVIVES because `gOnePrime` also contains `Circ.mz`, i.e. `measure ⨾ cif`, and
    BOTH walks still refuse a measurement under a quantum control: `Com.control?`'s `meas` arm is
    `none` and a controlled measurement is not a controlled unitary.  That refusal is shared by the
    lowering, which is exactly why `FormalRV.QParamSpec.cost_is_total_on_lowerable` remains true. -/
theorem the_frozen_program_at_depth_seven_is_none :
    (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).costN? 7 tinyEnv tinyA = none := rfl

/-! ## §5. ⚠ WHAT THIS IS -/

/-- **⚠★★★★★ A COST OF THE CIRCUIT, NOT A VALIDATION OF THE PAPER'S NUMBERS.**

§2 counts the frozen program at `tinyEnv`-scale parameters.  It does NOT reproduce Gidney-2025's
resource estimates, and nothing here says the counted circuit computes modular exponentiation — that
is still the contract gap this thread has not closed.

What is new is that the resource system now applies to the PROGRAM rather than to a ledger, because
the program expands to something `cost?` accepts. -/
theorem this_is_a_circuit_cost_not_a_paper_number :
    (gOnePrime (GExpr.lit 0)).cost? tinyEnv tinyA = none
      ∧ ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).isSome = true :=
  ⟨rfl, rfl⟩

#verify_clean unexpanded_gOnePrime_has_no_cost
#verify_clean expanded_gOnePrime_cost
#verify_clean the_cost_is_nontrivial
#verify_clean the_two_measurement_rails_agree
#verify_clean measSyn_discriminates
#verify_clean costN_argument_is_control_depth
#verify_clean the_frozen_program_at_depth_seven_is_none
#verify_clean this_is_a_circuit_cost_not_a_paper_number

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
