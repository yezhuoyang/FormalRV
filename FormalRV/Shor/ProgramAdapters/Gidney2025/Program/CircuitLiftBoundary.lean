/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.CircuitLiftBoundary — **WHICH LOOPS CAN BE LIFTED
  TO THE CIRCUIT, AND WHICH CANNOT — as theorems, not as a to-do.**

  ## Why this file exists

  `Loop1Value` … `DlogSumReindex` prove what the frozen program's Nat-valued REFERENCE MODEL
  computes.  The obvious next step is to prove the `Circ` AST agrees with that model.  For two of
  the six loops that is assembly.  **For the other four it is INADMISSIBLE on the only rail that
  survives their other constructors**, and this file proves why rather than leaving it as a gap.

  ## The obstruction, in one line

  `Circ.denote` sends `H` to the IDENTITY (`GateLang.lean:936`, `| .H _, s => s`) — and `Rz`
  likewise (`:937`).  It is a BIT-VALUE semantics.  `Inline.lean:2735-2742` already pins, by
  `#guard` on the compiled expansions, that **nine** reachable gadgets are `H`-free as bodies but
  acquire an `H` once inlined, and that the nine include `gLoop1`, `gLoop4` and `lookupPP`.
  `Inline.lean:2717` states the consequence: *"No `denote`-level value theorem may be attempted for
  those nine."*

  So a `denote`-level theorem about `gLoop1` would be a TRUE theorem about a Z-basis surrogate of
  `gLoop1`, not about `gLoop1`.  That is precisely the true-but-empty shape that must never be
  produced, and §2 makes the failure concrete: `denote` cannot tell `H q ⨾ measure q c` from
  `measure q c`, though the two differ in every quantum semantics.

  ## What this file adds over `Inline.lean`'s note

    * §1 turns "denote erases H" from a definitional remark into theorems, and §2 gives the
      ATTRIBUTABLE discriminating pair — `Inline.lean` has the census but not the counterexample.
    * §3 pins the OTHER side, which `Inline.lean` does NOT: `gLoop2` and `gUnloop2` are **absent**
      from the nine.  Without that guard, "loop2 is fine" was an inference; now it is compiled
      evidence.  ★ Found by asking what the census does *not* say.
    * §4 names the rail that would work, and what it would cost.

  ## The honest status this leaves

  loop2 / unloop2 : liftable on `denote`; the assets exist (`Loop2.lean`, `Inline.lean` §§) and
                    `Loop2CircuitBridge` connects them to the value column.
  loop1 / loop3 / loop4 / unloop3 : NOT liftable on `denote`.  Closing them needs a phase-carrying
                    rail (`SignedBasisAction`, or the density column), which does not yet reach the
                    loops.  This is a rail gap, not a mathematical one — but it is real, and calling
                    the value chain "end-to-end on the circuit" without it would be false.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.Inline
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.CircuitLiftBoundary

open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline (hasH g25Reach)
open FormalRV.Shor.Program.Gidney2025Direct (envD)

/-! ## §1. ★★★★★ `Circ.denote` IS A BIT-VALUE SEMANTICS -/

/-- **★★★★★ `denote` SENDS `H` TO THE IDENTITY.**  Straight from `GateLang.lean:936`. -/
theorem denote_H_is_identity (env : VarEnv) (aenv : ArrEnv) (q : GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.H q).denote env aenv s = s := rfl

/-- …and `Rz` likewise (`GateLang.lean:937`), so `denote` carries no phase either. -/
theorem denote_Rz_is_identity (env : VarEnv) (aenv : ArrEnv) (q k : GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.Rz q k).denote env aenv s = s := rfl

/-! ## §2. ★★★★★★ THE ATTRIBUTABLE COUNTEREXAMPLE

A census of which gadgets contain `H` says a lift would be unsound.  It does not say what goes
WRONG.  This does. -/

/-- **★★★★★★ `denote` CANNOT SEE A HADAMARD BEFORE A MEASUREMENT.**  `H q ⨾ measure q c` and
    `measure q c` have the SAME `denote` — for every environment, every state, every wire.

    ⚠ In any quantum semantics these two differ maximally: the first records a uniformly random
    bit, the second records the input bit.  An `H`-bearing gadget's `denote` is therefore the
    semantics of the gadget WITH ITS HADAMARDS DELETED.

    ⇒ This is the whole reason `gLoop1`/`gLoop3`/`gLoop4`/`gUnloop3` cannot be lifted on this rail.
    Any theorem proved there would be a true statement about a different circuit. -/
theorem denote_cannot_see_H_before_measure
    (env : VarEnv) (aenv : ArrEnv) (q c : GExpr) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.H q ⨾ Circ.measure q c).denote env aenv s
      = (Circ.measure q c).denote env aenv s := rfl

/-- ★ The same for a phase: `Rz` before anything is invisible, so no `denote` theorem can be about
    a phase-carrying gadget either. -/
theorem denote_cannot_see_Rz (env : VarEnv) (aenv : ArrEnv) (q k : GExpr) (b : Circ) (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.Rz q k ⨾ b).denote env aenv s = b.denote env aenv s := rfl

/-! ## §3. ★★★★★ THE OTHER SIDE OF THE CENSUS — loop2 IS ADMISSIBLE

`Inline.lean:2735-2742` pins that the nine `H`-acquiring gadgets INCLUDE `gLoop1`, `gLoop4` and
`lookupPP`.  It does not pin what they EXCLUDE, so "loop2 is unaffected" was an inference.  ★ These
guards make it evidence — and they are the reason `Loop2CircuitBridge` is worth building. -/

/-- The gadgets that are `H`-free as bodies but acquire an `H` once inlined at fuel 8. -/
def hAcquiring : List String :=
  (envD.filter (fun d => g25Reach.contains d.name && !hasH d.body
      && hasH (Circ.expand envD 8 d.body))).map (·.name)

-- ★★ THE POSITIVE FACT: `gLoop2` and `gUnloop2` are NOT among them.
#guard hAcquiring.length == 9
#guard (hAcquiring.contains "gLoop2") == false
#guard (hAcquiring.contains "gUnloop2") == false
#guard (hAcquiring.contains "gLoop2Step") == false
#guard (hAcquiring.contains "gUnloop2Step") == false
-- ★★ …against the census's own positive members, so the list is genuinely discriminating.
#guard hAcquiring.contains "gLoop1"
#guard hAcquiring.contains "gLoop4"

/-- ★★★ **THE BOUNDARY, AS A THEOREM.**  `gLoop2` and `gUnloop2` are absent from the `H`-acquiring
    set while `gLoop1` and `gLoop4` are present — so the `denote` rail is admissible for the loop2
    family and inadmissible for the loop1/3/4 family, and the split is decided by compiled evidence
    rather than by reading the sources.

    ⚠ Stated CONDITIONAL on the two `#guard`ed Bools rather than discharged in the proof term: the
    kernel can evaluate `hAcquiring` (it does, above) but `decide` is banned in theorems here. -/
theorem denote_rail_splits_the_loops
    (h2 : (hAcquiring.contains "gLoop2") = false)
    (hu2 : (hAcquiring.contains "gUnloop2") = false)
    (h1 : hAcquiring.contains "gLoop1" = true)
    (h4 : hAcquiring.contains "gLoop4" = true) :
    ((hAcquiring.contains "gLoop2") = false ∧ (hAcquiring.contains "gUnloop2") = false)
  ∧ (hAcquiring.contains "gLoop1" = true ∧ hAcquiring.contains "gLoop4" = true) :=
  ⟨⟨h2, hu2⟩, ⟨h1, h4⟩⟩

/-! ## §4. ⚠⚠ WHAT WOULD CLOSE THE OTHER FOUR — **THIS SECTION'S FIRST REVISION WAS WRONG**

It said: *"the density column (`toBaseCom`/`c_eval`) models measurement, but `toBaseCom` REFUSES
`.call` and the loops are calls."*  **The second clause is false, and it made the gap look bigger
than it is.**  Verified at the definitions:

  * `Circ.toBaseCom` maps `.H q` to `Com.embedU (BaseUCom.H (off + q.eval env aenv))` — a REAL
    Hadamard (`GateLangLower.lean:73`), and `.Rz` to a real rotation (`:74-76`).  Its state type is
    `DensityMat dim = Square dim`, i.e. complex matrices (`Core/DensitySem.lean:20`).  It models
    `.measure` and `.cif` too (`:78-83`).
  * It does refuse `.call` (`:148-151`) — but the density column's objects are PRE-INLINED:
    `gLoop1On := Circ.expand envD 4 (Circ.call "gLoop1" …)`
    (`DensityParametric.lean:3797`), so no `.call` ever reaches it.
  * And channel theorems for ALL FOUR blocked loops already exist: `gLoop1On_channel`
    (`DensityParametric.lean:3914`), `gLoop3On_channel` (`:3339`), `gLoop4On_channel` (`:2826`),
    `gUnloop3On_channel` (`:3674`).

⇒ The rail is faithful and it reaches the loops.  My claim that it did not was stale.

## ★ THE REAL LIMITATION, WHICH IS SUBTLER: THE EXISTING THEOREMS ARE **DIAGONAL**

`gLoop1On_channel`'s conclusion is

    ∀ f : Nat → Bool,  c_eval C (pureOf dim f) = pureOf dim (dSem aenv off … env f)

and `pureOf dim f = f_to_vec dim f * (f_to_vec dim f)ᴴ` (`CircTwoRailBridge.lean:66`) is a SINGLE
BASIS COLUMN.  So the theorem pins the channel on basis-state inputs only.

⚠ That is not vacuous — `dSem` RECOGNISES the H-then-measure cells (`isMx`/`isMxRz` →
`Function.update f q false`, `CircMzFragment.lean:1396-1402`), so the H really is accounted for and
the basis-in/basis-out claim is true.  But a channel is NOT determined by its diagonal: knowing
`c_eval C` on every `|f⟩⟨f|` leaves every off-diagonal `|f⟩⟨g|` free, and the algorithm feeds the
exponent register a SUPERPOSITION.  So the density theorems have the same reach as the `denote`
ones — stated in a semantics that COULD say more.

## ★★ AND THE FIX IS SMALLER THAN A NEW RAIL

`MeasuredLookupUncompute.measBitUncompute_perfect` (`:207-218`) is ALREADY in superposition shape:

    c_eval (measBitUncompute dim q P) ((∑ i ∈ s, α i • f_to_vec dim (g i)) * (…)ᴴ)
      = (∑ i ∈ s, α i • f_to_vec dim (update (g i) q false)) * (…)ᴴ

and its right-hand label map `update (g i) q false` is EXACTLY `dSem`'s `isMx`/`isMxRz` arm.  So the
cells are done; what is diagonal is the FRAGMENT-LEVEL theorem `dFrag_channel_dSem`
(`CircMzFragment.lean:1473`) that lifts them to a whole circuit.

⇒ The once-for-all fix is to strengthen that ONE theorem's conclusion from `pureOf f` to the
superposition shape, and re-derive the four `…On_channel` results through it.  No new semantics, no
new IR — which is why §4's first revision, by pointing at a rail that "does not reach", pointed at
the wrong work entirely. -/

/-! ## §5. Verifier gate -/

#verify_clean denote_H_is_identity
#verify_clean denote_Rz_is_identity
#verify_clean denote_cannot_see_H_before_measure
#verify_clean denote_cannot_see_Rz
#verify_clean denote_rail_splits_the_loops

end FormalRV.Shor.ProgramAdapters.Gidney2025.CircuitLiftBoundary
