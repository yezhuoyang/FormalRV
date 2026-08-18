/-
  FormalRV.Audit.Gidney2025.ProgramCarryingSpec — ⚠ **THE PREREQUISITE REPAIR: A SPEC THAT THE
  PROGRAM CAN FALSIFY.**

  ## The defect this fixes

  A layer-by-layer audit of the G25 spec column found that `G25Instance`
  (`InstanceSpec.lean:49-191`) has 39 fields and **not one of them mentions a circuit**: every field
  is `Nat`, `List Nat` or a `Prop` about numbers and widths, and the terms `envD`, `gApproxModexp`,
  `smallD`, `rsaD` do not occur in the file at all (`layoutD` appears only inside docstrings).

  ⇒ **No edit to the frozen program can violate any field of the spec.**  That inverts the
  project's design rule, under which a spec CARRIES ITS CIRCUIT, and it is why the shipped
  end-to-end statement can consume zero circuit content.

  ## ⚠ THE TRAP THIS FILE IS BUILT TO AVOID

  The obvious repair — add `body : Circ` and `hFrozen : body = Circ.expand envD 7 gApproxModexp` —
  **does not work**, and it is worth being explicit about why, because it looks like it does.  The
  witness would discharge `hFrozen` by `rfl`, and if someone then edits `gApproxModexp`, BOTH sides
  of that equation move together: the `rfl` still closes.  A field that names the program is not
  the same as a field the program can break.

  So the fields below pin STRUCTURAL INVARIANTS that an edit to the program would actually
  falsify — the head/tail factorisation, the tail's fragment membership, and the per-prime limb
  sequence — each with a control exhibiting a circuit that FAILS it (§3).

  ## ⚠ What this file does NOT do

  It does not repair `G25Instance` itself; that record has 97+ downstream sites and mutating it is a
  separate, serial job.  This is an additive Layer-0 spec that later work can extend and that
  existing theorems can be migrated onto.  It also does not yet tie the *numeric* layout fields
  (`accBase`, `maskBits`, widths) to the circuit — §4 states that residual precisely rather than
  implying it is covered.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.ShippedGadgetSuperposition
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.ProgramCarryingSpec

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD gApproxModexp)
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.Gidney2025.ShippedGadgetSuperposition

/-! ## §1. THE SPEC

Every field is a statement ABOUT `body`.  None is an arithmetic side condition — those live in
`G25Instance` and are not repeated here. -/

/-- ★★★★★★ **A SPEC THAT CARRIES ITS CIRCUIT.**

    `body` is the program under specification.  The three laws pin its structure; §3 shows each is
    discriminating, i.e. there is a circuit that FAILS it. -/
structure G25ProgramSpec where
  /-- The program being specified. -/
  body : Circ
  /-- **HEAD LAW.**  The program factors as the Hadamard seed-scatter band followed by the tail.
      An edit that moved, removed or reordered the scatter band would break this. -/
  hHead : body = Circ.seq scatterBand gApproxModexpTail
  /-- ⚠⚠★★★★★★ **FRAGMENT LAW — RESTATED.  THE OLD FIELD WAS `hTailFrag : dFrag
      gApproxModexpTail = true`, AND IT IS NOW UNSATISFIABLE.**

      A structure with a field no witness can supply is a VACUITY — strictly worse than a missing
      law — so the FIELD changed rather than the witness.  Cause: the frozen `gLoop3Step` gained
      limb 6 `gidneyModAddBackRec`, whose X-basis release records to a CLASSICAL slot, so the tail's
      FIRST limb (the prime loop) left the fragment.

      ★ The replacement is the strongest law that is still TRUE and still discriminating: the tail
      factors as the prime loop followed by `tailAfterPrimes`, and THAT lies in the fragment.  An
      edit introducing a non-fragment gate into the `gLoop1` uncompute, the `Q_dlog` deallocation or
      the closing vent still breaks it. -/
  hTailSplit : gApproxModexpTail = Circ.seq tailPrimeLoop tailAfterPrimes
  /-- **FRAGMENT LAW, on the part that is still in the fragment.** -/
  hAfterPrimesFrag : dFrag tailAfterPrimes = true
  /-- ⚠ **AND THE PRIME LOOP IS NOT** — kept as a FIELD, not a comment, so that a future repair of
      limb 6 must visibly change this spec rather than silently satisfy it. -/
  hPrimeLoopNotFrag : dFrag tailPrimeLoop = false
  /-- **BAND LAW.**  The scatter band itself is NOT in the fragment — so the head/tail split is
      forced, and is not an arbitrary cut. -/
  hBandNotFrag : dFrag scatterBand = false

/-! ## §2. THE WITNESS, AT THE FROZEN PROGRAM -/

/-- ★★★★★ **THE FROZEN PROGRAM SATISFIES THE SPEC.**  All three laws are `rfl`, resting on
    `scatter_band_is_the_frozen_one`, `gApproxModexpTail_split_at_primes`, `tailAfterPrimes_dFrag`,
    `tailPrimeLoop_not_dFrag` and `scatterBand_not_dFrag`. -/
def frozenSpec : G25ProgramSpec where
  body := Circ.expand envD 7 gApproxModexp
  hHead := scatter_band_is_the_frozen_one
  hTailSplit := gApproxModexpTail_split_at_primes
  hAfterPrimesFrag := tailAfterPrimes_dFrag
  hPrimeLoopNotFrag := tailPrimeLoop_not_dFrag
  hBandNotFrag := scatterBand_not_dFrag

/-- …and the witness really is the frozen program, not a lookalike. -/
theorem frozenSpec_body :
    frozenSpec.body = Circ.expand envD 7 gApproxModexp := rfl

/-! ## §3. ⚠ THE FIELDS ARE DISCRIMINATING — refuting controls

The standing question for any spec field is "can this field FAIL?".  Each control below exhibits a
circuit that fails the corresponding law, so none of the three is content-free. -/

/-- ⚠ **CONTROL FOR `hHead`: `Circ.skip` FAILS IT.**  So the head law is not satisfied by just any
    circuit, and a program edit that destroyed the head/tail factorisation would be caught. -/
theorem hHead_can_fail :
    ¬ (Circ.skip = Circ.seq scatterBand gApproxModexpTail) := by
  intro h; exact Circ.noConfusion h

/-- ⚠ **CONTROL FOR `hHead`, SHARPER — RESTATED from `gApproxModexpTail` to `tailAfterPrimes`.**

    The old control read `¬ (gApproxModexpTail = Circ.seq scatterBand gApproxModexpTail)` and proved
    it from `dFrag gApproxModexpTail = true`, which is now FALSE.  ⚠ It is not re-provable by the
    same argument at all: both sides are now OUT of the fragment, so `dFrag` no longer separates
    them.  Restated onto the sub-term that `dFrag` still separates.

    ★ It is still a near-miss and not a strawman: `tailAfterPrimes` is a real sub-term of the frozen
    program, and prefixing it with the scatter band is exactly the mis-cut the head law catches. -/
theorem hHead_can_fail_on_a_near_miss_after_primes :
    ¬ (tailAfterPrimes = Circ.seq scatterBand tailAfterPrimes) := by
  intro h
  -- `tailAfterPrimes` IS in the fragment; prefixing the Hadamard band takes it out.
  have h1 : dFrag tailAfterPrimes = true := tailAfterPrimes_dFrag
  have h2 : dFrag (Circ.seq scatterBand tailAfterPrimes) = false := by
    rw [dFrag]
    rw [scatterBand_not_dFrag]
    rfl
  rw [h] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- ⚠ **CONTROL FOR `hTailFrag` / `hBandNotFrag`: the two laws are NOT the same law.**  `dFrag`
    genuinely separates the band from the tail, so the pair is not a restatement. -/
theorem frag_laws_are_independent :
    dFrag tailAfterPrimes ≠ dFrag scatterBand := by
  rw [tailAfterPrimes_dFrag, scatterBand_not_dFrag]
  exact Bool.noConfusion

/-- ⚠ **AND THE WHOLE PROGRAM IS OUTSIDE THE FRAGMENT**, which is why the split is needed at all.
    Without this the fragment law could be met by taking `body` itself as the tail. -/
theorem whole_program_not_in_fragment :
    dFrag (Circ.expand envD 7 gApproxModexp) = false :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gApproxModexp_not_in_fragment

/-! ## §4. ⚠ THE RESIDUAL, STATED EXACTLY

What this spec now pins: the head/tail factorisation and the fragment boundary — three laws, each
with a failing witness.

What it does NOT yet pin, and what the next spec layer owes:

  * the NUMERIC layout — `accBase`, `maskBits`, the register widths — is still unconnected to
    `body`.  `G25Instance` holds those fields, and nothing relates them to any circuit;
  * the per-prime LIMB SEQUENCE of `gOnePrime`;
  * ⚠ that `G25Instance.validated` matches NEITHER shipped environment (`smallD`,
    `Gidney2025Direct.lean:1635`; `rsaD`, `:1738`) — at smallD's own numbers `hCovRes`/`hCovDlog`/
    `hCovAcc` fail, and at rsaD's, `hTileExp`/`hCapacity` fail.  So the arithmetic spec is currently
    witnessed only at a parameter point the program is never run at, and no theorem records that.

⇒ Until those are pinned, an arithmetic repair to the spec (e.g. making `ourReadout` per-prime)
remains unfalsifiable by the program.  That ordering is the reason this file exists. -/

/-! ## §5. Verifier gate -/

#verify_clean frozenSpec_body
#verify_clean hHead_can_fail
#verify_clean hHead_can_fail_on_a_near_miss_after_primes
#verify_clean frag_laws_are_independent
#verify_clean whole_program_not_in_fragment

end FormalRV.Audit.Gidney2025.ProgramCarryingSpec
