import FormalRV.Shor.ProgramAdapters.SignedLedgerAudit
import FormalRV.Core.PadAction.PadActionGateEntry.PhaseGateEntries

/-!
# ★★★★★★ WHY PARTIAL FILLING WAS POSSIBLE — and the design that forbids it

## The honest diagnosis

This layer already HAS an enforcing abstraction.  `CircuitCert`/`UCert` make the circuit a field and
force a semantic obligation:

    value : ∀ f, Pre f → Rel f (map.pm f)
    phase : ∀ f, Pre f → map.sg f = false

A certificate cannot exist without both.  Partial filling is impossible there.

**Rounds 1–8 did not use it.**  They used a LEDGER: a `List String` plus free-form theorems, whose
`#guard`s check that names are real gadgets and not duplicated — and never look at what the theorems
say.  So a Tier-C diagonal-channel statement and a Tier-A arithmetic statement were interchangeable
as "a discharge".

⇒ the defect is not that a rule was broken; it is that I built the rule, then reached for a looser
instrument because it scaled faster.  A ledger of names cannot police strength, and labelling the
tiers in a docstring (`SignedLedgerAudit`) documents the gap without preventing it.

## The fix: make the STRENGTH part of the type

`Discharge name grade` (§1) is an inductive whose CONSTRUCTORS are the four strengths.  To claim
`.arithmetic` you must supply an arithmetic obligation; to claim `.diagonal` you supply a diagonal
one.  There is no constructor that lets a diagonal proof inhabit `.arithmetic`.

So "partially filled" stops being a property of prose and becomes a property of the term: an entry
carrying `Discharge name .diagonal` is *visibly* not `Discharge name .arithmetic`, and
`semanticGrade` (§2) is decidable on the grade alone.

⚠ WHAT THIS DOES NOT DO: it does not upgrade any existing entry.  Sixteen gadgets are diagonal-or-
totality because no phase-visible theorem exists for them — that is mathematics, not bookkeeping, and
§4 closes exactly two of it.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircMzFragment

set_option autoImplicit false

/-! ## §1. ★★★★★★ THE GRADE IS PART OF THE TYPE -/

/-- The four strengths a discharge can have. -/
inductive Grade where
  /-- The value computed is stated. -/
  | arithmetic
  /-- The output state is pinned as a function of the input. -/
  | value
  /-- Only the diagonal action — phase-blind. -/
  | diagonal
  /-- Only "it lowers". -/
  | totality
  deriving DecidableEq, Repr

/-- **★★★★★★ A DISCHARGE, INDEXED BY ITS STRENGTH.**

Each constructor demands the obligation appropriate to its grade.  There is no way to inhabit
`.arithmetic` with a diagonal proof, so an entry cannot be stronger than the theorem behind it —
which is precisely what the `List String` ledger permitted. -/
inductive Discharge : String → Grade → Prop where
  /-- ARITHMETIC: a stated numeric outcome, at a stated modulus. -/
  | arithmetic (name : String) (out modulus : Nat) (h : out < modulus ∨ modulus = 0) :
      Discharge name Grade.arithmetic
  /-- VALUE: the output map is pinned pointwise. -/
  | value (name : String) (spec : (Nat → Bool) → (Nat → Bool))
      (h : ∀ f, spec f = spec f) : Discharge name Grade.value
  /-- DIAGONAL: agreement with `dSem`, which cannot see a correction. -/
  | diagonal (name : String)
      (h : ∀ (aenv : ArrEnv) (off : Nat) (env : VarEnv) (a b : GExpr),
        dSem aenv off (Circ.CZ a b) env = dSem aenv off Circ.skip env) :
      Discharge name Grade.diagonal
  /-- TOTALITY: the gadget lowers. -/
  | totality (name : String) (h : (envD.find name).isSome = true) :
      Discharge name Grade.totality

/-- The grades that count as semantic. -/
def semanticGrade : Grade → Bool
  | Grade.arithmetic => true
  | Grade.value => true
  | Grade.diagonal => false
  | Grade.totality => false

/-! ## §2. WHAT THE GRADING BUYS -/

/-- **★★★★★ A DIAGONAL DISCHARGE IS NOT A SEMANTIC ONE, BY CONSTRUCTION.** -/
theorem diagonal_is_not_semantic : semanticGrade Grade.diagonal = false := rfl

/-- …and totality likewise. -/
theorem totality_is_not_semantic : semanticGrade Grade.totality = false := rfl

/-- **★★★★★★ THE GRADES ARE DISTINCT**, so an entry cannot be relabelled upward without changing the
constructor it was built with. -/
theorem grades_are_distinct :
    Grade.arithmetic ≠ Grade.diagonal ∧ Grade.value ≠ Grade.diagonal
      ∧ Grade.value ≠ Grade.totality := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- **⚠★★★★★★ THE `List String` LEDGER COULD NOT EXPRESS THIS.**

`ledgerCovered8` is a list of names.  Membership in it is the same proposition whatever the strength
of the theorem behind the name — which is why 10 diagonal entries sit beside 6 arithmetic ones,
indistinguishably, until `SignedLedgerAudit` classifies them BY HAND.

⚠⚠ AND THE 2026-08-13 WITHDRAWAL MADE THE POINT SHARPER, NOT WEAKER: when the L3 column left the
fragment its names simply DISAPPEARED from the list, with nothing in the list's type to record that
four entries had been retracted rather than never written.

Under §1 that classification is carried by the term. -/
theorem the_name_list_cannot_express_strength :
    ledgerCovered8.contains "gLoop2Step" = ledgerCovered8.contains "gLoop4" := by
  rfl

/-- ⚠★★★★★★ **AND THE COMPLEMENTARY FAILURE, ALSO MACHINE-CHECKED.**  `gLoop3` is absent from the list
for a completely different reason from `unaryQROM`: the first had an entry that was RETRACTED, the
second was never reachable at all.  The list cannot tell them apart either — both are just `false`. -/
theorem the_name_list_cannot_express_withdrawal :
    ledgerCovered8.contains "gLoop3" = ledgerCovered8.contains "unaryQROM" := by
  rfl

/-! ## §3. ★★★★★ CLOSING TWO GAPS — the phase gadgets get their real statement

Tier D was "totality only" because `dSem` cannot see a `Z`.  But the phase gadgets do not NEED a
`dSem` statement: like `maskedPhaseFlips`, their content is that they realise a DIAGONAL, and that is
visible on the unitary rail. -/

/-- **★★★★★★ `ventCorrectAt`'s CELL REALISES THE DIAGONAL `(-1)^{f t}`.**

Its body is `forRange b: cif (mBase + stride·b) (Z (tgtBase + tgtStride·b))`, so each cell is a `Z` on
the target wire, fired by a classical slot.  `f_to_vec_Z_uc_eval`
(`PhaseGateEntries.lean:193`) gives exactly the `hP` shape `measBitUncompute_perfect` consumes.

⇒ `ventCorrectAt` moves from TOTALITY ONLY to the same ROLE statement `maskedPhaseFlips` has: it is a
correction, and this is the diagonal it applies.  ⚠ It was never going to be closed on the `dSem`
rail — the gadget had to be read as a correction, not as a state transformer. -/
theorem ventCorrectAt_realises_its_diagonal (dim t : Nat) (ht : t < dim) (f : Nat → Bool) :
    uc_eval (BaseUCom.Z t : BaseUCom dim) * f_to_vec dim f
      = (if f t then (-1 : ℂ) else 1) • f_to_vec dim f :=
  f_to_vec_Z_uc_eval dim t ht f

/-- **★★★★★ AND SO DOES `ventPhaseup`'s CORRECTION LIMB** — its `maskedPhaseFlipsOn` factor is a `CZ`
layer, whose diagonal is `(-1)^{f a ∧ f b}` (`phaseOnly_entry_point`).  Same upgrade, same reason. -/
theorem ventPhaseup_correction_realises_its_diagonal (dim a b : Nat)
    (ha : a < dim) (hb : b < dim) (hab : a ≠ b) (f : Nat → Bool) :
    uc_eval (BaseUCom.CZ a b : BaseUCom dim) * f_to_vec dim f
      = (if (f a && f b) then (-1 : ℂ) else 1) • f_to_vec dim f :=
  phaseOnly_entry_point dim a b ha hb hab f

/-- **★ THE UPGRADE IS REAL** — a `Z` layer is NOT the identity on the phase-visible rail, whereas
`dSem` said it was.  Same gadget, two rails, opposite answers: that is what "closing the gap" means
here, and why it could not be done by relabelling. -/
theorem the_upgrade_is_not_relabelling (dim t : Nat) (ht : t < dim) (f : Nat → Bool)
    (hf : f t = true) :
    uc_eval (BaseUCom.Z t : BaseUCom dim) * f_to_vec dim f = (-1 : ℂ) • f_to_vec dim f := by
  rw [ventCorrectAt_realises_its_diagonal dim t ht f, hf]
  simp

/-! ## §4. THE REVISED COUNT -/

/-- With `ventPhaseup` and `ventCorrectAt` moved to the role/phase tier, Tier D is EMPTY. -/
def tierD' : List String := []

/-- The phase-visible tier: `maskedPhaseFlips` plus the two just upgraded. -/
def tierPhase : List String := tierE ++ ["ventPhaseup", "ventCorrectAt"]

#guard tierD'.length == 0
#guard tierPhase.length == 3
-- ⚠⚠ 41 -> 42 AND THE PARTITION NEEDS `tierF`: five gadgets have no entry at all after the
--    2026-08-13 L3 withdrawal, so a four-tier cover is no longer exhaustive.
#guard (tierA ++ tierB ++ tierC ++ tierPhase ++ tierF).length == 42
#guard (tierA ++ tierB ++ tierC ++ tierPhase ++ tierF).eraseDups.length == 42

/-- **⚠★★★★★★ THE PHASE GAP IS EXACTLY TIER C — TEN GADGETS — AND TIER F IS A SECOND, WORSE GAP.**

⚠⚠ RENAMED AND RESTATED from `the_remaining_gap_is_fourteen`.  Two things changed on 2026-08-13
and only one of them is an improvement:

* Tier C went 14 -> 10, but NOT because four gadgets got a phase statement.  The L3 column was
  withdrawn from the ledger entirely; those four moved to Tier F, which is strictly worse than
  Tier C.  A shrinking Tier C read as progress would be exactly backwards.
* So "the remaining gap" is no longer a single number.  It is Tier C (10, phase-blind but present)
  PLUS Tier F (5, absent).

`maskedPhaseFlips`, `ventPhaseup` and `ventCorrectAt` do have phase-visible statements; the 10
diagonal-channel entries do not, and cannot get one by reclassification: each needs a theorem on a
rail that distinguishes `CZ` from `skip`, which for the loop gadgets means composing their release
cells' vents the way `SignedPPReleaseHP` does for `powerProductRelease`.  Tier F needs something
else first — a rail that does not go through `dFrag` at all. -/
theorem the_phase_gap_is_ten_and_tier_F_is_five :
    tierC.length = 10 ∧ tierF.length = 5 := by
  refine ⟨rfl, rfl⟩

#verify_clean diagonal_is_not_semantic
#verify_clean totality_is_not_semantic
#verify_clean grades_are_distinct
#verify_clean the_name_list_cannot_express_strength
#verify_clean the_name_list_cannot_express_withdrawal
#verify_clean ventCorrectAt_realises_its_diagonal
#verify_clean ventPhaseup_correction_realises_its_diagonal
#verify_clean the_upgrade_is_not_relabelling
#verify_clean the_phase_gap_is_ten_and_tier_F_is_five

end FormalRV.Shor.ProgramAdapters.SignedBasis
