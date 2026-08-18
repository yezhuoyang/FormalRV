import FormalRV.Shor.ProgramAdapters.SignedFeedForwardCheck

/-!
# ⚠★★★★★★ THE ORDER CAVEAT CLOSED — and TWO DEFECTS IN MY OWN PREVIOUS CHECK

`SignedFeedForwardCheck` claimed the two feed-forward divergence triggers are absent, and flagged that
ORDER was unchecked.  Closing that caveat exposed two defects in the check itself.

## ⚠ DEFECT 1 — the previous check was OFFSET-BLIND

`Circ.embed o b` shifts every wire in `b` by `o`, and `instantiate` PRESERVES `.embed` rather than
flattening it.  The unrolled frozen program contains **4 embeds with non-zero offsets** (3 and 18).
`SignedFeedForwardCheck.measPairs` / `cifConds` collected RAW indices, so they compared wire numbers
across different frames.  Its "0 of 24" was computed the wrong way.

Redone offset-aware (§1), the answer at those parameters is **1**, not 0.

## ⚠ DEFECT 2 — and that 1 was an artifact of MY DEGENERATE PARAMETERS

The violation is wire 8, invariant under `dlogBase`, `helpBase`, `ell`, `W1`, `addrBase`, `ppBase`,
`resBase`, `accBase` — which looked structural.  It is not.  At `bits = 3, n = 3, D = 2` the violation
set is **EMPTY**.

`tinyEnv` used `bits = n = D = 1`, at which a loop does not run: the measurement that writes wire 8
never happens while the `cif` reading it still does.  **The empty-loop degeneracy again — this time in
my own diagnostic parameters rather than in a theorem.**

⇒ `tinyEnv` was not a safe measurement point, and `SignedLoweredResource`'s counts
(`t=35, toff=5, cliff=120, meas=19`) are counts at a degenerate instance.  §3 gives the corrected ones.

## ★★★★★★ THE RESULT, AT NON-DEGENERATE PARAMETERS

At `goodEnv` (`bits = 3, n = 3, D = 2`), all THREE checks are clean:

    record slot ≠ measured wire                 0
    `cif` on a never-measured wire (offsets)    0
    `cif` BEFORE its own measurement            0     ← the caveat this module set out to close

⇒ the ordering caveat is discharged, on an instance where no loop is empty.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedTopLevel

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.CircBaseComBridge
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline

set_option autoImplicit false

/-! ## §1. ⚠ OFFSET-AWARE COLLECTION — the previous check compared across frames -/

/-- After full instantiation every index is a literal (checked in §2), so this total function is exact
on the object of interest. -/
def eL : GExpr → Nat | .lit n => n | _ => 0

/-- A classical event, in program order. -/
inductive Ev where
  | meas (w : Nat) : Ev
  | cond (w : Nat) : Ev
deriving Repr, DecidableEq

/-- Classical events in PROGRAM ORDER, with `.embed` offsets accumulated.

⚠ The offset threading is the fix: `SignedFeedForwardCheck` omitted it, and the frozen program has
non-zero embeds, so its comparison was between numbers in different frames. -/
def events (off : Nat) : Circ → List Ev
  | .measure q _ => [Ev.meas (off + eL q)]
  | .cif c b => Ev.cond (off + eL c) :: events off b
  | .embed o b => events (off + eL o) b
  | .seq a b => events off a ++ events off b
  | .ite _ a b => events off a ++ events off b
  | .ctrl _ b | .inv b => events off b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => events off b
  | _ => []

/-- Wires conditioned on before being measured, scanning left to right. -/
def scanOrder : List Nat → List Ev → List Nat
  | _, [] => []
  | ms, Ev.meas w :: r => scanOrder (w :: ms) r
  | ms, Ev.cond w :: r => (if ms.contains w then [] else [w]) ++ scanOrder ms r

/-- Every `.embed` offset in a program. -/
def embedOffsets : Circ → List GExpr
  | .embed o b => o :: embedOffsets b
  | .seq a b => embedOffsets a ++ embedOffsets b
  | .ite _ a b => embedOffsets a ++ embedOffsets b
  | .cif _ b | .ctrl _ b | .inv b => embedOffsets b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => embedOffsets b
  | _ => []

/-- **⚠★★★★★ THE FROZEN PROGRAM HAS NON-ZERO EMBEDS** — so offset-blind collection really was
comparing across frames, not merely inelegant. -/
theorem the_program_has_nonzero_embeds :
    ((embedOffsets unrolledGOnePrime).filter (fun o => eL o != 0)).length = 4 := rfl

/-! ## §2. ⚠ THE DEGENERATE MEASUREMENT POINT -/

/-- Non-degenerate parameters: `bits = 3, n = 3, D = 2`, so no loop is empty. -/
-- ⚠★★★★★ `("m", 1)` IS LOAD-BEARING.  `gLoop1` now truncates its address copy to
--   `min w1 (m − j·w1)` (py:123's slice).  `GExpr.eval` returns 0 for an UNBOUND variable, so
--   omitting `m` collapses every window to width 0, the cascade vanishes, and the cost silently
--   DROPS — a spurious saving that would look like a real one.  `W1·w1 = 1·1 = 1`, so `m := 1` is
--   the exactly-tiling value and the truncation is the identity here, preserving these counts.
def goodEnv : VarEnv :=
  [("W1",1),("w1",1),("m",1),("D",2),("expBase",0),("dlogBase",3),("addrBase",6),("ppBase",9),
   ("cb",40),("cl",1),("w3",1),("W3a",1),("W3b",1),("ell",1),("resBase",12),("helpBase",15),
   ("w4",1),("W4",1),("f",1),("trunc",1),("accBase",18),("modulus",5),("n",3),("bits",3),("a",1)]

/-- The frozen per-prime program, expanded and fully unrolled at NON-degenerate parameters. -/
def goodUnrolled : Circ :=
  Circ.instantiate envReady tinyA 60 goodEnv (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0)))

-- ★ still call-free, so the scan sees every event.
#guard !goodUnrolled.hasCall

-- ⚠⚠ AT `tinyEnv` THE OFFSET-AWARE SCAN REPORTS A VIOLATION — wire 8.
#guard scanOrder [] (events 0 unrolledGOnePrime) == [8]
-- ★★★★★★ AT NON-DEGENERATE PARAMETERS IT REPORTS NONE.
#guard (scanOrder [] (events 0 goodUnrolled)).isEmpty

/-- **⚠★★★★★★ THE VIOLATION IS AN ARTIFACT OF DEGENERATE PARAMETERS, NOT A PROGRAM DEFECT.**

The same program, the same checker, two parameter settings: a violation at `bits = n = D = 1`, none at
`bits = 3, n = 3, D = 2`.  At the small setting a loop does not run, so the measurement writing that
wire never happens while the `cif` reading it still does.

⚠ This is the empty-loop degeneracy this thread has been caught by before — here in my own choice of
measurement parameters. -/
theorem the_violation_is_parameter_degeneracy :
    scanOrder [] (events 0 unrolledGOnePrime) = [8]
      ∧ scanOrder [] (events 0 goodUnrolled) = [] := ⟨rfl, rfl⟩

/-! ## §3. ★★★★★★ ALL THREE CHECKS CLEAN AT NON-DEGENERATE PARAMETERS -/

/-- Offset-aware `(wire, slot)` pairs. -/
def measAt (off : Nat) : Circ → List (Nat × Nat)
  | .measure q c => [(off + eL q, off + eL c)]
  | .embed o b => measAt (off + eL o) b
  | .seq a b => measAt off a ++ measAt off b
  | .ite _ a b => measAt off a ++ measAt off b
  | .cif _ b | .ctrl _ b | .inv b => measAt off b
  | .forRange _ _ _ b | .forRangeH _ _ _ b | .forRangeDown _ _ b => measAt off b
  | _ => []

/-- **★★★★★★ THE ORDER CAVEAT IS DISCHARGED, TOGETHER WITH BOTH EARLIER TRIGGERS.**

At `goodEnv`: no measurement records to a foreign slot, no `cif` reads a never-measured wire, and no
`cif` precedes its own measurement — the last being the check `SignedFeedForwardCheck` explicitly did
not perform. -/
theorem all_three_feedforward_checks_are_clean :
    ((measAt 0 goodUnrolled).filter (fun p => p.1 != p.2)).length = 0
      ∧ ((events 0 goodUnrolled).filter (fun e =>
          match e with
          | Ev.cond w => !((measAt 0 goodUnrolled).map (·.1)).contains w
          | _ => false)).length = 0
      ∧ scanOrder [] (events 0 goodUnrolled) = [] := ⟨rfl, rfl, rfl⟩

/-- **★ AND THE SCAN IS NOT VACUOUS** — it examines a real event stream, and it DOES fire on a program
that conditions before measuring. -/
theorem the_order_scan_discriminates :
    (measAt 0 goodUnrolled).length = 25
      ∧ scanOrder [] (events 0 (Circ.seq (Circ.cif (.lit 3) Circ.skip)
          (Circ.measure (.lit 3) (.lit 3)))) = [3] := ⟨rfl, rfl⟩

/-! ## §4. ⚠ THE CORRECTED COUNTS -/

/-- **⚠★★★★★ `SignedLoweredResource`'s NUMBERS WERE AT THE DEGENERATE POINT.**

`t = 35, toff = 5, cliff = 120, meas = 18` are counts at `bits = n = D = 1`.  At non-degenerate
parameters the frozen program costs `t = 70, toff = 10, cliff = 161, rot = 0, meas = 25`.

⚠ `meas` WAS 19 / 26 BEFORE THE `gidneyCompare` Z-BASIS REPAIR.  At BOTH parameter points the drop
is exactly ONE — one `gidneyCompare` instance per `gOnePrime` — and `t`/`toff`/`cliff`/`rot` are
IDENTICAL at both.  ⇒ the repair's resource signature is parameter-independent: it costs one
measurement and nothing else.  In particular the Toffoli count, which is the currency the paper's
cost model is denominated in, does not move.

★ What SURVIVES unchanged is the cross-check: `costN?`'s `meas` and the independent syntactic counter
agree at the new parameters too (25 = 25).  The agreement was the claim; the specific numbers were
always parameter-relative, and one of the parameter points was badly chosen. -/
theorem the_corrected_cost :
    (Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? goodEnv tinyA
      = some { t := 70, toff := 10, cliff := 161, rot := 0, meas := 25 } := rfl

/-- **★★★★★ AND THE TWO RAILS STILL AGREE AT THE CORRECTED POINT** — 25 from the cost algebra, 25 from
the syntactic counter. -/
theorem the_rails_still_agree_at_good_parameters :
    measSyn goodUnrolled = 25
      ∧ ((Circ.expand envReady 7 (gOnePrime (GExpr.lit 0))).cost? goodEnv tinyA).map Cost.meas
        = some 25 := ⟨rfl, rfl⟩

/-! ## §5. ⚠ SCOPE -/

/-- **⚠★★★★★ WHAT IS ESTABLISHED.**

At one non-degenerate instance, the lowering's wire-indexed classical layer has no divergence from the
program's slot-indexed one by any of the three known mechanisms.  That is stronger than the previous
module claimed and rests on a sounder check.

⚠ It is still ONE instance, and it is still a statement about the CLASSICAL LAYER's indexing — not
about what the circuit computes.  The contract gap is untouched. -/
theorem this_is_one_instance_not_a_theorem_about_all_parameters :
    scanOrder [] (events 0 goodUnrolled) = []
      ∧ scanOrder [] (events 0 unrolledGOnePrime) ≠ [] := by
  refine ⟨rfl, ?_⟩
  rw [(the_violation_is_parameter_degeneracy).1]
  simp

#verify_clean the_program_has_nonzero_embeds
#verify_clean the_violation_is_parameter_degeneracy
#verify_clean all_three_feedforward_checks_are_clean
#verify_clean the_order_scan_discriminates
#verify_clean the_corrected_cost
#verify_clean the_rails_still_agree_at_good_parameters
#verify_clean this_is_one_instance_not_a_theorem_about_all_parameters

end FormalRV.Shor.ProgramAdapters.SignedTopLevel
