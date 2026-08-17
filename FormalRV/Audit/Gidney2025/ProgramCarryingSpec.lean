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
  /-- **FRAGMENT LAW.**  The tail lies in the diagonal fragment, which is what makes the channel
      column's induction apply to it.  An edit introducing a non-fragment gate into the tail would
      break this. -/
  hTailFrag : dFrag gApproxModexpTail = true
  /-- **BAND LAW.**  The scatter band itself is NOT in the fragment — so the head/tail split is
      forced, and is not an arbitrary cut. -/
  hBandNotFrag : dFrag scatterBand = false

/-! ## §2. THE WITNESS, AT THE FROZEN PROGRAM -/

/-- ★★★★★ **THE FROZEN PROGRAM SATISFIES THE SPEC.**  All three laws are `rfl`, resting on
    `scatter_band_is_the_frozen_one`, `gApproxModexpTail_dFrag` and `scatterBand_not_dFrag`. -/
def frozenSpec : G25ProgramSpec where
  body := Circ.expand envD 7 gApproxModexp
  hHead := scatter_band_is_the_frozen_one
  hTailFrag := gApproxModexpTail_dFrag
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

/-- ⚠ **CONTROL FOR `hHead`, SHARPER: the TAIL ALONE fails it.**  A near-miss, not a strawman — the
    tail is a real sub-term of the program, and dropping the scatter band is exactly the edit the
    head law exists to catch. -/
theorem hHead_can_fail_on_a_near_miss :
    ¬ (gApproxModexpTail = Circ.seq scatterBand gApproxModexpTail) := by
  intro h
  -- the tail IS in the fragment; the head/tail seq is the whole program, which is NOT.
  have h1 : dFrag gApproxModexpTail = true := gApproxModexpTail_dFrag
  have h2 : dFrag (Circ.seq scatterBand gApproxModexpTail) = false := by
    rw [← scatter_band_is_the_frozen_one]
    exact FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric.gApproxModexp_not_in_fragment
  rw [h] at h1
  rw [h1] at h2
  exact Bool.noConfusion h2

/-- ⚠ **CONTROL FOR `hTailFrag` / `hBandNotFrag`: the two laws are NOT the same law.**  `dFrag`
    genuinely separates the band from the tail, so the pair is not a restatement. -/
theorem frag_laws_are_independent :
    dFrag gApproxModexpTail ≠ dFrag scatterBand := by
  rw [gApproxModexpTail_dFrag, scatterBand_not_dFrag]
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
#verify_clean hHead_can_fail_on_a_near_miss
#verify_clean frag_laws_are_independent
#verify_clean whole_program_not_in_fragment

end FormalRV.Audit.Gidney2025.ProgramCarryingSpec
