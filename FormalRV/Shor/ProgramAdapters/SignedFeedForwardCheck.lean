import FormalRV.Shor.ProgramAdapters.SignedLoweredResource

/-!
# ⚠★★★★★★ THE FEED-FORWARD CAVEAT, CHECKED ON THE FROZEN PROGRAM — both triggers ABSENT

`SignedFuelDiscipline` proved the frozen per-prime program lowers to a real `BaseCom`.  That result
inherits a recorded caveat: **`toBaseCom` is FEED-FORWARD UNFAITHFUL** — it discards the classical
slot.  `lowerReady_sound` is TOTALITY, not faithfulness, so "it lowers" does NOT mean "the lowering
behaves like the program".

This module checks whether the caveat actually bites here.  It does not.

## The two triggers, and the measurement

`toBaseCom` handles the classical layer by WIRE INDEX, not by slot:

* `.measure q _` → `Com.meas (off + q) …` — the RECORD SLOT (second argument) is dropped entirely.
* `.cif c b`     → `Com.meas (off + c) …` — the condition is read as a WIRE.

So the lowering can diverge from the program in exactly two ways, and both are decidable:

1. a `.measure q c` with `c ≠ q` — the program records somewhere the lowering will not read;
2. a `.cif c` whose `c` is never measured — the program reads a slot the lowering has no source for.

Measured over the fully-unrolled frozen program (`unrolledGOnePrime`, call-free, every loop expanded):

    measurements                              19   (a THIRD rail agreeing with §3 of the last module)
    with record slot ≠ measured wire           0
    `cif` conditions                          24
    conditioning on a never-measured wire      0
    distinct measured wires                   10

⇒ neither trigger fires.  Every measurement records to its own wire, and every classical condition
reads a wire that is measured somewhere.

## ⚠ WHAT THIS ESTABLISHES, EXACTLY

These are the two NECESSARY conditions for `toBaseCom`'s wire-indexed reading to agree with the
program's slot-indexed one.  Their absence removes the two known divergence mechanisms.

**It is not a proof of faithfulness.**  ORDER is not checked: a `cif` that precedes its own
measurement would satisfy both checks and still diverge.  §4 says so rather than letting "0 and 0" read
as a semantic theorem.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ⚠ THE LOWERING DROPS THE CLASSICAL SLOT -/

/-- **⚠★★★★★★ `toBaseCom` IGNORES A MEASUREMENT'S RECORD SLOT.**

The second argument of `.measure` does not appear on the right — the lowering indexes the classical
layer by WIRE.  This is the recorded feed-forward unfaithfulness, as one equation. -/
theorem toBaseCom_drops_the_record_slot {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (q c : GExpr) :
    (Circ.measure q c).toBaseCom aenv dim env off
      = some (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip) := rfl

/-- **⚠★★★★★ AND IT IS GENUINELY BLIND TO THE SLOT** — two programs recording the SAME wire to
DIFFERENT slots lower identically.  The discriminating pair, so the defect is measured rather than
described. -/
theorem two_different_slots_lower_the_same {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    (Circ.measure (.lit 3) (.lit 3)).toBaseCom aenv dim env off
      = (Circ.measure (.lit 3) (.lit 7)).toBaseCom aenv dim env off := rfl

/-- **⚠★ AND `cif` READS ITS CONDITION AS A WIRE**, the other half of the same indexing choice. -/
theorem cif_conditions_on_a_wire {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (c : GExpr) (b : Circ) (x : BaseCom dim)
    (hb : b.toBaseCom aenv dim env off = some x) :
    (Circ.cif c b).toBaseCom aenv dim env off
      = some (Com.meas (off + c.eval env aenv) x Com.cskip) := by
  show (match b.toBaseCom aenv dim env off with
        | some y => some (Com.meas (off + c.eval env aenv) y Com.cskip)
        | none => none) = _
  rw [hb]

/-! ## §2. ★★★★★★ NEITHER TRIGGER FIRES ON THE FROZEN PROGRAM -/

/-- Every `(measured wire, record slot)` pair in a program. -/
def measPairs : Circ → List (GExpr × GExpr)
  | .measure q c => [(q, c)]
  | .seq a b | .ite _ a b => measPairs a ++ measPairs b
  | .cif _ b | .ctrl _ b | .embed _ b | .inv b => measPairs b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measPairs b
  | _ => []

/-- Every classical condition in a program. -/
def cifConds : Circ → List GExpr
  | .cif c b => c :: cifConds b
  | .seq a b | .ite _ a b => cifConds a ++ cifConds b
  | .ctrl _ b | .embed _ b | .inv b => cifConds b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => cifConds b
  | _ => []

-- ★★★★★★ TRIGGER 1 — the frozen program NEVER records to a slot other than the measured wire.
-- ⚠ 19 → 18 and 24 → 23 FROM THE `gidneyCompare` Z-BASIS REPAIR.  `Circ.mz q` is
--   `measure q q ⨾ cif q (X q)`, so deleting one contributes BOTH a measurement and a `cif`.
--   ★ The two TRIGGER checks below are unaffected and still empty — the repair removed a
--   well-formed measure/cif pair, it did not introduce a slot/wire separation.
#guard (measPairs unrolledGOnePrime).length == 18
#guard ((measPairs unrolledGOnePrime).filter (fun p => p.1 != p.2)).isEmpty

-- ★★★★★★ TRIGGER 2 — every `cif` reads a wire that IS measured somewhere.
#guard (cifConds unrolledGOnePrime).length == 23
#guard ((cifConds unrolledGOnePrime).filter
    (fun c => !((measPairs unrolledGOnePrime).map (·.1)).contains c)).isEmpty

-- ★ …on 10 distinct wires, so measurement is genuinely repeated (the recycling the paper describes).
#guard ((measPairs unrolledGOnePrime).map (·.1)).eraseDups.length == 10

/-- **★★★★★★ BOTH DIVERGENCE MECHANISMS ARE ABSENT FROM THE FROZEN PROGRAM.** -/
theorem neither_feedforward_trigger_fires :
    ((measPairs unrolledGOnePrime).filter (fun p => p.1 != p.2)).length = 0
      ∧ ((cifConds unrolledGOnePrime).filter
          (fun c => !((measPairs unrolledGOnePrime).map (·.1)).contains c)).length = 0 :=
  ⟨rfl, rfl⟩

/-- **★ AND THE CHECKS DISCRIMINATE** — a program that DOES separate slot from wire is caught, so §2's
zeros are a property of the frozen program rather than of the checker. -/
theorem the_checks_catch_a_separated_slot :
    ((measPairs (Circ.measure (.lit 3) (.lit 7))).filter (fun p => p.1 != p.2)).length = 1
      ∧ ((cifConds (Circ.cif (.lit 5) Circ.skip)).filter
          (fun c => !((measPairs (Circ.cif (.lit 5) Circ.skip)).map (·.1)).contains c)).length = 1 :=
  ⟨rfl, rfl⟩

/-! ## §3. ★ A THIRD RAIL ON THE MEASUREMENT COUNT -/

/-- **★★★★★ THREE INDEPENDENT COUNTS AGREE ON 18.**

`Circ.costN?`'s cost algebra, the previous module's `measSyn`, and this module's `measPairs` — three
traversals written for different purposes — all give 18 measurements for the frozen program.

⚠ All three moved together from 19 when the `gidneyCompare` Z-basis release was repaired.  That they
agreed BEFORE and agree AFTER is the point: a single edit to a vocabulary gadget propagated through
three independently-written traversals without desynchronising them. -/
theorem three_rails_agree_on_eighteen :
    (measPairs unrolledGOnePrime).length = 18
      ∧ measSyn unrolledGOnePrime = 18
      ∧ ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? tinyEnv tinyA).map Cost.meas
        = some 18 := ⟨rfl, rfl, rfl⟩

/-! ## §4. ⚠ WHAT IS AND IS NOT ESTABLISHED -/

/-- **⚠★★★★★★ THESE ARE NECESSARY CONDITIONS, NOT FAITHFULNESS.**

§2 removes the two KNOWN mechanisms by which `toBaseCom`'s wire-indexed classical layer can diverge
from the program's slot-indexed one.  It does NOT check ORDER: a `cif` occurring BEFORE the measurement
of its wire would pass both checks and still diverge, because the lowering would read a wire that has
not yet been written.

⇒ the honest statement is "the two known triggers are absent", not "the lowering is faithful".  Stated
because `0` and `0` invite the stronger reading, and this thread's whole history is that shape.

The theorem below exhibits the unchecked case: a `cif` before its measure passes §2's checks. -/
theorem order_is_not_checked :
    ((cifConds (Circ.seq (Circ.cif (.lit 3) Circ.skip) (Circ.measure (.lit 3) (.lit 3)))).filter
      (fun c => !((measPairs (Circ.seq (Circ.cif (.lit 3) Circ.skip)
        (Circ.measure (.lit 3) (.lit 3)))).map (·.1)).contains c)).length = 0 := rfl

/-- **⚠ AND THE LOWERING RESULT IS STILL A LOWERING.**

Combining: the frozen program lowers (`expanded_gOnePrime_lowers`), its two feed-forward divergence
triggers are absent (§2), and it has a checkable cost (previous module).  None of that says the
resulting `BaseCom` computes modular exponentiation — the contract gap is untouched. -/
theorem still_no_contract :
    lowerReady (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))) = true
      ∧ ((measPairs unrolledGOnePrime).filter (fun p => p.1 != p.2)).length = 0 := ⟨rfl, rfl⟩

#verify_clean toBaseCom_drops_the_record_slot
#verify_clean two_different_slots_lower_the_same
#verify_clean cif_conditions_on_a_wire
#verify_clean neither_feedforward_trigger_fires
#verify_clean the_checks_catch_a_separated_slot
#verify_clean three_rails_agree_on_eighteen
#verify_clean order_is_not_checked
#verify_clean still_no_contract

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
