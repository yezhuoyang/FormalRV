/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.RunwayHeadroom
  ════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **The accumulator bound the fold-level invariant was missing, named and
  DISCHARGED from one wire per segment.**

  ## What this repairs

  `Fold/Witness` §7 proves a defect: `WindowInv` constrains the control, the addresses, the ancillas,
  the ADDEND positions and the carry-ins, and **nothing about the accumulator's augend value**.  So it
  admits a state whose segment register is maximal, at which the carry-runway adder's own precondition
  `segReg + addend < 2^(gSep+1)` fails for every nonzero addend — and therefore no nonzero increment
  can satisfy a per-window value step whose only antecedent is `WindowInv`.

  ★ The missing condition is not a new inequality to assume.  It is **one bit per segment**: the
  runway.  `segReg` is a `gSep+1`-bit read whose top bit IS the runway
  (`RunwayAdderFunctional.segRunway`), and the addend digit is `gSep` bits.  So

      runway bit clear  ⇒  segReg < 2^gSep,   addend < 2^gSep  ⇒  sum < 2^(gSep+1).

  That is `RunwayClear ⇒ PostReadNoOverflow`, §2, with no analytic content whatsoever — the runway bit
  exists precisely to absorb the carry, and "it has not been consumed yet" is the whole hypothesis.

  ## ⚠★★★★★ …and why this does NOT close the gap

  `RunwayClear` is **not preserved by a window**, and §3 proves the arithmetic reason: a segment at
  `2^gSep - 1` plus an addend of `1` gives `2^gSep`, whose bit `gSep` is SET.  One add can consume the
  runway.  So `RunwayClear` cannot be hoisted into `WindowInv` as a tenth field and re-established
  window by window — the ONLY route is to bound how much deviation accumulates over the whole fold.

  ⇒ **That is exactly the paper's carry-runway deviation bound** (Gidney–Ekerå 2021's approximate
  adder analysis), and it is why the obligation is analytic and probabilistic rather than clerical.
  What §1–§3 buy is that the obligation is now *one named field about one wire per segment*, with the
  implication to the adder's precondition discharged, instead of an unstated hole in a bundle.

  ## Scope

  Nothing here is about a phase, a window body, or the fold.  It is the state predicate and its
  consequence, plus the negative result that the predicate is not inductive.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Preservation
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.BQAlgo (decodeReg cuccaroAdder)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segReg segBase)
open FormalRV.Shor.ProgramAdapters.GE2021FoldPreservation (PostReadNoOverflow)

set_option autoImplicit false

/-! ## §1. THE FIELD — one wire per segment -/

/-- **Every segment still has its runway.**

`segReg gSep m` is a `gSep+1`-bit read of `cuccaroAdder.augendIdx (segBase gSep m)`; its TOP bit,
index `gSep`, is the runway (`RunwayAdderFunctional.segRunway`).  `RunwayClear` says that bit is
`false` in each of the `pc` segments — i.e. no segment has yet consumed its carry headroom.

Stated on a bare `f : Nat → Bool` rather than a `DState`, because that is the shape
`PostReadNoOverflow` and `segReg` both take; `RunwayClearAt` below is the offset version. -/
def RunwayClear (gSep pc : Nat) (f : Nat → Bool) : Prop :=
  ∀ m, m < pc → f (cuccaroAdder.augendIdx (segBase gSep m) gSep) = false

/-- The same condition on a `DState`'s qubit map, read at accumulator base `q` — the shape
`WindowInv`'s other accumulator fields use. -/
def RunwayClearAt (gSep q pc : Nat) (t : DState) : Prop :=
  RunwayClear gSep pc (fun i => t.1 (i + q))

/-! ## §2. ★★★★★ THE IMPLICATION — the adder's precondition, from the runway bit alone -/

/-- **★★★★★ A CLEAR RUNWAY GIVES THE ADDER ITS NO-OVERFLOW PRECONDITION.**

`PostReadNoOverflow` is exactly the `hno` slot of `Runway/ValueFold.gRunwayAdd_accumulates`
(`Preservation.hno_of_postReadNoOverflow` is the connection).  This discharges it from one bit per
segment, at every parameter — no bound on the word, no bound on the number of windows, no analysis.

The two halves: `decodeReg_succ_of_top_false` drops the clear top bit, so the augend is `< 2^gSep`;
the addend digit is a `gSep`-bit read, so `decodeReg_lt` bounds it by `2^gSep` unconditionally. -/
theorem postReadNoOverflow_of_runwayClear (gSep pc : Nat) (f : Nat → Bool)
    (h : RunwayClear gSep pc f) : PostReadNoOverflow gSep pc f := by
  intro m hm
  have haug : segReg gSep m f < 2 ^ gSep := by
    show decodeReg (cuccaroAdder.augendIdx (segBase gSep m)) (gSep + 1) f < 2 ^ gSep
    rw [FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.decodeReg_succ_of_top_false
      _ _ _ (h m hm)]
    exact FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.decodeReg_lt _ _ _
  have hadd : decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep f < 2 ^ gSep :=
    FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional.decodeReg_lt _ _ _
  have hsplit : 2 ^ gSep + 2 ^ gSep = 2 ^ (gSep + 1) := by rw [pow_succ]; ring
  omega

/-- The offset form, for a caller holding a `DState`. -/
theorem postReadNoOverflowAt_of_runwayClearAt (gSep q pc : Nat) (t : DState)
    (h : RunwayClearAt gSep q pc t) : PostReadNoOverflow gSep pc (fun i => t.1 (i + q)) :=
  postReadNoOverflow_of_runwayClear gSep pc _ h

/-! ## §3. ⚠★★★★★ THE FIELD IS NOT INDUCTIVE — why this is a re-siting, not a closure -/

/-- **⚠★★★★★ ONE ADD CAN CONSUME THE RUNWAY.**

A segment holding `2^gSep - 1` — the maximum with a clear runway — plus an addend of `1` gives
`2^gSep`, whose bit `gSep` is SET.  So the very next window sees a segment with no headroom.

⇒ `RunwayClear` is **not** preservable window-by-window and cannot become a tenth `WindowInv` field.
Bounding the accumulated deviation across the whole fold is the paper's own analysis, and this is the
one-line reason it cannot be replaced by an invariant. -/
theorem one_add_can_consume_the_runway (gSep : Nat) :
    Nat.testBit (2 ^ gSep - 1 + 1) gSep = true := by
  have hpos : 0 < 2 ^ gSep := by positivity
  have hEq : 2 ^ gSep - 1 + 1 = 2 ^ gSep := by omega
  rw [hEq]
  exact Nat.testBit_two_pow_self

/-- ⚠★ **…and the sum that does it is still in range**, so §3 is not describing an overflow of the
segment: `(2^gSep - 1) + 1 < 2^(gSep+1)`.  The runway absorbs the carry exactly once — that is what
it is for, and what makes the deviation ACCUMULATE rather than fail immediately. -/
theorem the_consuming_add_does_not_overflow_the_segment (gSep : Nat) :
    2 ^ gSep - 1 + 1 < 2 ^ (gSep + 1) := by
  have hpos : 0 < 2 ^ gSep := by positivity
  have hsplit : 2 ^ gSep + 2 ^ gSep = 2 ^ (gSep + 1) := by rw [pow_succ]; ring
  omega

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.postReadNoOverflow_of_runwayClear
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.postReadNoOverflowAt_of_runwayClearAt
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.one_add_can_consume_the_runway
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom.the_consuming_add_does_not_overflow_the_segment

end FormalRV.Shor.ProgramAdapters.GE2021FoldRunwayHeadroom
