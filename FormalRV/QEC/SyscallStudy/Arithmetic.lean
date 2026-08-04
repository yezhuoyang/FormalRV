/-
  FormalRV.QEC.SyscallStudy.Arithmetic
  ────────────────────────────────────
  **THE SYSCALL MODEL ON A REAL ARITHMETIC PROGRAM — AND WHY IT HAS ONLY ONE COLUMN.**

  `Calibration.lean` compares the model against verified `SurgeryGadget`s.  This module asks the
  same question of the Cuccaro ripple-carry adder, which is the gadget the study's owner most wants
  data on.

  ## ⚠ THE CENTRAL LIMITATION, STATED FIRST

  There is **no column ①** here, and this is not an omission of effort.  Column ① requires a
  `SurgeryGadget` — an explicit merged parity-check matrix — and **no `SurgeryGadget` exists
  anywhere on the arithmetic path.**  `adderPPM` routes through `GadgetToLaS`'s `GadgetKind`
  catalog to `ScheduleLaS` / `LaSCorrectFull`, which is a DIFFERENT verification track from
  `SurgeryGadget` / `verify_surgery_gadget`.  So for arithmetic the model's prediction cannot be
  checked against a rigorous count; it can only be checked for internal consistency.

  ## What IS proved, and what is only evaluated

  * The COST LAWS are theorems, proved for EVERY flat PPM program in `SurgeryFlat.lean`
    (`rounds_prog`, `merge_count_prog`, `tStates_prog`) and instantiated here at the adder.
  * The NUMBERS (180 merges at width 2, etc.) are `#eval` output — interpreter corroboration, NOT
    proofs.  They are marked as such and never used as a hypothesis.

  ## ⚠ A headline in the tree that is weaker than it reads

  `CuccaroAdderDemo.adderPPM_routes_to_verified` is titled "THE FULL CUCCARO ADDER … ROUTES
  ENTIRELY TO VERIFIED LATTICE SURGERY".  Its first conjunct is `progGadgets_each_verified`
  (`GadgetToLaS.lean:734-736`), whose proof `fun _ _ => gadgetFor_implements_spec _` DISCARDS both
  the program and the membership hypothesis.  §3 proves that conjunct holds for the EMPTY program,
  which is what "vacuous" means here.  The adder-specific content is the second conjunct alone, and
  that is proved by `native_decide` — not kernel-checked.
-/
import FormalRV.QEC.Gidney21.CuccaroAdderDemo
import FormalRV.QEC.LatticeSurgery.SurgeryDemoMerge
import FormalRV.QEC.LatticeSurgery.SurgeryDemoCNOT
import FormalRV.QEC.Gidney21.RotatedMerge
import FormalRV.QEC.Parametric.PhysicalResource
import FormalRV.Verifier.ProofGate

namespace FormalRV.QEC.SyscallStudy.Arith

open FormalRV.BQAlgo
open FormalRV.QEC.Gidney21
open FormalRV.QEC.Parametric
open FormalRV.QEC.Parametric.ResourceLayers
open FormalRV.QEC.Parametric.PhysicalResource

/-! ## §1. The adder family, and the compiled object. -/

/-- The `n`-bit Cuccaro ripple-carry adder, lowered to PPM by the repo's own pipeline. -/
def adderN (n : Nat) : FormalRV.PPM.Prog.PPMProg := gadgetPPM (cuccaro_n_bit_adder_full n 0)

/-- `adderN 2` is the tree's `adderPPM`. -/
theorem adderN_two : adderN 2 = adderPPM := rfl

/-! ## §2. ★ THE COST LAWS, PROVED FOR EVERY WIDTH.

These are `SurgeryFlat.lean`'s whole-program theorems instantiated at the adder family.  They hold
at EVERY `n`, `d` and routing contract — no evaluation, no `decide`, no width bound.  The numerals
in §4 are corroboration of these laws, not independent claims. -/

/-- **★ ROUNDS = d × MERGES, at every adder width and every distance.**  So the model's time cost
for the adder is completely determined by its merge count and the contract's `d`. -/
theorem adder_rounds_law (S : RoutingSpec) (d mb n : Nat) :
    emittedRounds (compileFlat S d mb (adderN n)) = d * progMergesP (adderN n) :=
  rounds_prog S d mb (adderN n)

/-- **★ THE COMPILED MERGE COUNT IS THE SOURCE PROGRAM'S**, at every width. -/
theorem adder_merge_law (S : RoutingSpec) (d mb n : Nat) :
    emittedMergeCount (compileFlat S d mb (adderN n)) = progMergesP (adderN n) :=
  merge_count_prog S d mb (adderN n)

/-- **★ EVERY SEAM OPENED IS CLOSED**, at every width — the compiled adder leaves no dangling
merge.  This is the one structural correctness property that carries to arithmetic. -/
theorem adder_balanced (S : RoutingSpec) (d mb n : Nat) :
    emittedMergeCount (compileFlat S d mb (adderN n))
      = emittedSplitCount (compileFlat S d mb (adderN n)) :=
  balanced_prog S d mb (adderN n)

/-- **★ THE |T⟩ DEMAND OF THE COMPILED ADDER EQUALS THE SOURCE'S**, at every width. -/
theorem adder_tstates_law (S : RoutingSpec) (d mb n : Nat) :
    emittedTStates (compileFlat S d mb (adderN n)) = (ppmRes (adderN n)).tStates :=
  compiled_tStates_matches S d mb (adderN n)

/-- **★ ROUNDS ARE MONOTONE IN THE CODE DISTANCE**, at every width. -/
theorem adder_rounds_mono (S : RoutingSpec) (mb n d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    emittedRounds (compileFlat S d₁ mb (adderN n))
      ≤ emittedRounds (compileFlat S d₂ mb (adderN n)) := by
  rw [adder_rounds_law, adder_rounds_law]
  exact Nat.mul_le_mul_right _ h

/-! ## §3. ★ SEPARATING OBLIGATION — the tree's adder headline is vacuous in its first conjunct.

`progGadgets_each_verified` is proved `fun _ _ => gadgetFor_implements_spec _`.  If it carried
adder-specific content it could not hold of the empty program.  It does. -/

/-- **★ THE VACUITY, EXHIBITED.**  For the EMPTY program the gadget list is empty, so conjunct 1's
universal quantifier ranges over nothing — yet `progGadgets_each_verified` proves it by the very
same term it uses for the adder, because that term discards its arguments.  A conjunct that is
equally true of a program doing no arithmetic distinguishes nothing. -/
theorem empty_program_emits_no_gadget : progGadgets [] = [] := rfl

/-- ...and the empty program is genuinely not the adder: it compiles to no surgery at all. -/
theorem empty_is_not_the_adder (S : RoutingSpec) (d mb : Nat) :
    emittedMergeCount (compileFlat S d mb []) = 0 := rfl

/-! ### ★ WHICH CORPUS THEOREMS ARE NOT KERNEL-CHECKED.

`#verify_rejects` is the repo's dual gate (`ProofGate.lean:38`): it SUCCEEDS exactly when the named
theorem depends on a disallowed axiom, and ERRORS if the theorem is clean.  So each line below is a
BUILD-CHECKED assertion that the named result rests on `native_decide`'s compiler-trust axiom, not
on the kernel.  If any of them were ever repaired, this file would fail — which is the point.

This matters for the study because these are exactly the results a reader would take as licensing
"the adder routes to verified lattice surgery" and "the 3-patch merges are verified". -/

-- The adder headline and its two conjuncts.
#verify_rejects adderPPM_routes_to_verified
#verify_rejects adderPPM_fully_covered
#verify_rejects progGadgets_each_verified

-- Corpus gadgets whose `verify_surgery_gadget = true` is NOT kernel-checked.
#verify_rejects FormalRV.LatticeSurgery.SurgeryDemoMerge.surface3_xxx_merge_verifies
#verify_rejects FormalRV.LatticeSurgery.SurgeryDemoCNOT.surface3_zzz_merge_verifies
#verify_rejects FormalRV.QEC.Gidney21.rotatedXMerge27_verifies

-- Genuineness at d = 5, 7 in the corpus (Calibration.lean reproves these by kernel `decide`).
#verify_rejects FormalRV.QEC.Codes.Surface.logicalX5_valid
#verify_rejects FormalRV.QEC.Codes.Surface.logicalX7_valid

/-! ## §4. NUMERICAL COROBORATION — `#eval`, NOT PROOF.

⚠ Every number below is Lean INTERPRETER output.  It is evidence that the proved laws of §2 are
instantiated at the values reported in the study, and nothing more.  None is a theorem, and none is
used as a hypothesis anywhere.

Format: `(statements, merges, |T⟩, |CCZ⟩, rounds@d=3, routingPeak@d=3)`. -/

/-- The model's tally of the width-`n` adder at distance `d`. -/
def adderTally (d n : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let p := adderN n
  let ps := compileFlat stripRouting d 1000 p
  (p.length, emittedMergeCount ps, emittedTStates ps, emittedCczStates ps,
   emittedRounds ps, emittedRoutingPeak ps)

/-- Physical `prep`/`cx`/`meas` of the compiled adder under the rotated-surface `PhysSpec`. -/
def adderPhys (d n : Nat) : PhysRes :=
  physOfPhases rotatedPhys d (compileFlat stripRouting d 1000 (adderN n))

#eval adderTally 3 2   -- (272, 180, 28, 0, 540, 12)
#eval adderTally 3 3   -- (408, 270, 42, 0, 810, 12)
#eval adderTally 3 4   -- (544, 360, 56, 0, 1080, 12)
#eval adderTally 3 5   -- (680, 450, 70, 0, 1350, 12)
#eval adderTally 3 6   -- (816, 540, 84, 0, 1620, 12)
#eval adderTally 3 7   -- (952, 630, 98, 0, 1890, 12)

#eval adderPhys 3 3    -- preps 12042, cxs 48168, meas 12042
#eval adderPhys 5 3    -- preps 57510, cxs 230040, meas 57510
#eval adderPhys 7 3    -- preps 159138, cxs 636552, meas 159138

/-! ## §5. THE GATE. -/

#verify_clean adderN_two
#verify_clean adder_rounds_law
#verify_clean adder_merge_law
#verify_clean adder_balanced
#verify_clean adder_tstates_law
#verify_clean adder_rounds_mono
#verify_clean empty_program_emits_no_gadget
#verify_clean empty_is_not_the_adder

end FormalRV.QEC.SyscallStudy.Arith
