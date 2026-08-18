/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.GadgetTriples — **(a) CLOSED, BY ONE MASTER RULE
  RATHER THAN FORTY COPIES.**

  ## The reuse move

  `PerPrimeTriple` converted `gOnePrimeOn_channel` into a Hoare triple by hand.  Doing that for the
  other ~20 `…_channel` theorems in `DensityParametric` would be twenty near-identical proofs, and
  every one of them would go through the SAME upstream fact: each of those channel theorems is
  literally `CircMzFragment.dFrag_channel_dSem` applied to a `…_dFrag` certificate.

  ⇒ So the conversion belongs ONE LEVEL UP, at `dFrag`.  §1's `htriple_of_dFrag` is proved once and
  covers **every** gadget in the repository that carries a `dFrag` certificate — the ~40 in
  `DensityParametric` plus anything added later — without those gadgets' channel theorems even
  needing to exist.

  §2 then instantiates it at the shipped headline gadgets, one line each, so the coverage is not a
  claim about a generic rule but a list of theorems about named frozen objects.

  ## ⚠ THE STRENGTH, STATED ONCE

  `dFrag_channel_dSem` concludes on `pureOf dim f`.  Everything here is therefore BASIS-STATE
  strength, and `PerPrimeTriple` §2–§3 pins why that ceiling is structural rather than a defect of
  this file.  What these triples DO give, non-vacuously, is: the shipped gadget lowers (so it cannot
  be an unexpanded `call` — `HoareDensity.call_has_no_triple`), and on a basis input its lowered
  channel is exactly the `dSem` relabelling, with `.H` present rather than erased.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.PerPrimeTriple
import FormalRV.Verifier.ProofGate

set_option autoImplicit false

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.GadgetTriples

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct (envD)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.ProgramAdapters.CircMzFragment (dSem dSafe dFrag dFrag_channel_dSem)
open FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity (HTriple htriple_of_channel)
open FormalRV.Shor.ProgramAdapters.Gidney2025.PerPrimeTriple (BasisPred)
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric

/-! ## §1. ★★★★★★ THE MASTER RULE -/

/-- **★★★★★★ EVERY `dFrag` GADGET HAS A HOARE TRIPLE, AT ∀ WIDTH AND ∀ OFFSET.**

    On a basis-state precondition `BasisPred dim φ`, any circuit carrying a `dFrag` certificate and
    its wire conditions leaves a basis state whose label is `dSem`-of-the-input.

    ★ This is the whole of task (a) in one theorem.  Each named gadget below is a one-line
    instantiation, and any gadget added later inherits it for free — no per-gadget channel theorem is
    required, because `dFrag_channel_dSem` supplies the channel from the certificate alone.

    ⚠ Scope: BASIS-STATE strength (see the header).  It says nothing off the diagonal, and
    `DensityParametric.dSem_cannot_see_phase` proves it cannot. -/
theorem htriple_of_dFrag (dim off : Nat) (hd : 0 < dim) (c : Circ) (hfrag : dFrag c = true)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off c env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv
      (BasisPred dim φ) c
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off c env f)) := by
  obtain ⟨C, hC, hchan⟩ := dFrag_channel_dSem dim hd c hfrag aenv env off hsafe
  refine ⟨C, hC, ?_⟩
  rintro ρ ⟨f, rfl, hf⟩
  exact ⟨dSem aenv off c env f, hchan f, ⟨f, hf, rfl⟩⟩

/-- **★★★★★ THE POINTWISE FORM.**  A known input label goes to a known output label — the shape a
    caller wants when it is tracking one computational basis state through the gadget. -/
theorem htriple_of_dFrag_pointwise (dim off : Nat) (hd : 0 < dim) (c : Circ)
    (hfrag : dFrag c = true) (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off c env aenv)
    (f₀ : Nat → Bool) :
    HTriple dim off env aenv
      (fun ρ => ρ = pureOf dim f₀) c
      (fun ρ => ρ = pureOf dim (dSem aenv off c env f₀)) := by
  obtain ⟨C, hC, hchan⟩ := dFrag_channel_dSem dim hd c hfrag aenv env off hsafe
  exact ⟨C, hC, fun ρ hρ => by rw [hρ]; exact hchan f₀⟩

/-! ## §2. THE SHIPPED GADGETS — one line each

Each of these names a frozen object from `Gidney2025Direct`'s `envD`, expanded by the `…On` wrapper
that `DensityParametric` defines and proves `dFrag` for.  Nothing here is a lookalike. -/

/-- ★★★★★ **`gLoop1` — the exponent-window loop.** -/
theorem gLoop1On_triple (dim off : Nat) (hd : 0 < dim)
    (bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ)
      (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off
        (gLoop1On bigW1E w1E mE dE expE dlogE addrE ppE tOffE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (gLoop1On_dFrag _ _ _ _ _ _ _ _ _ _) env aenv hsafe φ

/-- ★★★★★ **`gLoop2` — the dlog-accumulation loop.** -/
theorem gLoop2On_triple (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gLoop2On dE clE modE dlogE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (gLoop2On dE clE modE dlogE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off (gLoop2On dE clE modE dlogE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (gLoop2On_dFrag _ _ _ _ _) env aenv hsafe φ

/-- ★★★★★ **`gUnloop2` — its uncompute.** -/
theorem gUnloop2On_triple (dim off : Nat) (hd : 0 < dim) (dE clE modE dlogE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (gUnloop2On dE clE modE dlogE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (gUnloop2On dE clE modE dlogE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧
        g = dSem aenv off (gUnloop2On dE clE modE dlogE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (gUnloop2On_dFrag _ _ _ _ _) env aenv hsafe φ

/-! ⚠⚠★★★★★★ **`gLoop3On_triple` AND `gUnloop3On_triple` ARE DELETED — 2026-08-13.**

Both were `htriple_of_dFrag` applied to `gLoop3On_dFrag` / `gUnloop3On_dFrag`, and
`DensityParametric` §16/§17 retracted those: the loops reach `gidneyModAddBackRec`, whose X-basis
release records into a CLASSICAL slot that is not its own wire, so `isMx` misses it and `dFrag`
falls through to its bare-`.measure` arm.

⚠⚠ **AND THEY ARE NOT RE-DERIVED, BECAUSE THEY WOULD NOW PROVE THEMSELVES.**  Both took
`hsafe : dSafe dim off (gLoop3On …) env aenv`.  `dSafe`'s catch-all arm is `False`, and the same
bare `.measure` lands in it, so that hypothesis is UNSATISFIABLE at every `dim`/`off`/`env`/`aenv`
— a vacuous re-proof would keep two ★★★★★ names and say nothing about either loop.

★ The FOUR loops that remain — `gLoop1`, `gLoop2`, `gUnloop2`, `gLoop4` — are untouched: their
`…_dFrag` theorems survive, so §1's master rule still delivers real triples for them. -/

/-- ★★★★★ **`gLoop4` — the accumulator loop.** -/
theorem gLoop4On_triple (dim off : Nat) (hd : 0 < dim)
    (w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ)
      (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off
        (gLoop4On w4E bigW4E fE truncE resE accE addrE ppE tOffE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (gLoop4On_dFrag _ _ _ _ _ _ _ _ _ _) env aenv hsafe φ

/-! ### §2b. The sub-gadgets the loops are built from

These matter independently: they are the objects a `htriple_seq` chain would need if a caller wants
a finer decomposition than the whole loop. -/

/-- ★★★★ **`cxCascade`** — the copy fan-out. -/
theorem cxCascadeOn_triple (dim off : Nat) (hd : 0 < dim) (nE csE cbE tsE tbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (cxCascadeOn nE csE cbE tsE tbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (cxCascadeOn nE csE cbE tsE tbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧
        g = dSem aenv off (cxCascadeOn nE csE cbE tsE tbE) env f)) :=
  htriple_of_dFrag dim off hd _ (cxCascadeOn_dFrag _ _ _ _ _) env aenv hsafe φ

/-- ★★★★ **`lookup`** — the QROM read. -/
theorem lookupOn_triple (dim off : Nat) (hd : 0 < dim)
    (aE WE addrE ppE posE strideE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM)) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM))
      (BasisPred dim (fun g => ∃ f, φ f ∧
        g = dSem aenv off (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM)) env f)) :=
  htriple_of_dFrag dim off hd _ (lookupOn_dFrag aE WE addrE ppE posE strideE tOffE) env aenv hsafe φ

/-- ★★★★ **`mxSweep`** — the X-basis release band.  This is the gadget `ReleaseTriple` handles at
    the `Release`-quoted level; here it is the `DensityParametric` wrapper, so both spellings of the
    release now carry triples. -/
theorem mxSweepOn_triple (dim off : Nat) (hd : 0 < dim) (WE bE sE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (mxSweepOn WE bE sE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (mxSweepOn WE bE sE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off (mxSweepOn WE bE sE) env f)) :=
  htriple_of_dFrag dim off hd _ (mxSweepOn_dFrag _ _ _) env aenv hsafe φ

/-- ★★★★ **`vent`** — the phase-correction gadget, feed-forward under `cif`. -/
theorem ventOn_triple (dim off : Nat) (hd : 0 < dim) (nE WE addrE plE phE tOffE mbE msE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (ventOn nE WE addrE plE phE tOffE mbE msE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (ventOn nE WE addrE plE phE tOffE mbE msE)
      (BasisPred dim (fun g => ∃ f, φ f ∧
        g = dSem aenv off (ventOn nE WE addrE plE phE tOffE mbE msE) env f)) :=
  htriple_of_dFrag dim off hd _ (ventOn_dFrag _ _ _ _ _ _ _ _) env aenv hsafe φ

/-- ★★★★ **`gidneyCompare`** — the modular comparison. -/
theorem gidneyCompareOn_triple (dim off : Nat) (hd : 0 < dim) (nE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (gidneyCompareOn nE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (gidneyCompareOn nE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off (gidneyCompareOn nE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (gidneyCompareOn_dFrag _ _) env aenv hsafe φ

/-- ★★★★ **`modAddBack`** — the modular add-back. -/
theorem modAddBackOn_triple (dim off : Nat) (hd : 0 < dim) (bitsE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv) (hsafe : dSafe dim off (modAddBackOn bitsE pE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (modAddBackOn bitsE pE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧ g = dSem aenv off (modAddBackOn bitsE pE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (modAddBackOn_dFrag _ _ _) env aenv hsafe φ

/-- ★★★★ **`addConstMeasured`** — the measured constant adder. -/
theorem addConstMeasuredOn_triple (dim off : Nat) (hd : 0 < dim) (WE dE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hsafe : dSafe dim off (addConstMeasuredOn WE dE cbE) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ) (addConstMeasuredOn WE dE cbE)
      (BasisPred dim (fun g => ∃ f, φ f ∧
        g = dSem aenv off (addConstMeasuredOn WE dE cbE) env f)) :=
  htriple_of_dFrag dim off hd _ (addConstMeasuredOn_dFrag _ _ _) env aenv hsafe φ

/-! ## §3. ★★ THE RULE SET COMPOSES ON THESE

A triple per gadget is only useful if `htriple_seq` accepts the pairs.  It does, and the composite's
post is the composite's own `dSem` — which is a real check that the master rule's post is stated in
the form the SEQ rule can consume. -/

/-- ★★★★★ **TWO SHIPPED GADGETS CHAIN.**  `cxCascade ⨾ lookup` — the opening pair of every loop
    body — carries a triple built from the two leaf triples by `htriple_seq` alone.

    ★ Note this does NOT need `Circ.seq`'s own `dFrag` certificate: the composition is done by the
    Hoare rule, which is the point of having one. -/
theorem cascade_then_lookup_triple (dim off : Nat) (hd : 0 < dim)
    (nE csE cbE tsE tbE aE WE addrE ppE posE strideE tOffE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (h1 : dSafe dim off (cxCascadeOn nE csE cbE tsE tbE) env aenv)
    (h2 : dSafe dim off (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM)) env aenv)
    (φ : (Nat → Bool) → Prop) :
    HTriple dim off env aenv (BasisPred dim φ)
      (Circ.seq (cxCascadeOn nE csE cbE tsE tbE) (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM)))
      (BasisPred dim (fun g => ∃ f', (∃ f, φ f ∧
          f' = dSem aenv off (cxCascadeOn nE csE cbE tsE tbE) env f) ∧
        g = dSem aenv off (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM)) env f')) :=
  FormalRV.Shor.ProgramAdapters.Gidney2025.HoareDensity.htriple_seq dim off env aenv _ _ _ _ _
    (cxCascadeOn_triple dim off hd nE csE cbE tsE tbE env aenv h1 φ)
    (lookupOn_triple dim off hd aE WE addrE ppE posE strideE tOffE env aenv h2 _)

/-! ## §4. ★★ NON-VACUITY

The master rule's two hypotheses are exactly what stops it being universal: `dFrag` REJECTS a bare
Hadamard and every `call`, so no unexpanded gadget and no superposition-creating gate can enter. -/

/-- ★★★ **`dFrag` REJECTS A BARE HADAMARD.**  So §1 cannot be applied to the program's superposition
    source, and the basis-state ceiling is enforced by the hypothesis rather than by convention.

    ⇒ This is the syntactic counterpart of `DensityParametric` §22's observation that
    `gApproxModexp` — whose first statement is a Hadamard band — admits no channel theorem. -/
theorem dFrag_rejects_H (q : GExpr) : dFrag (Circ.H q) = false := rfl

/-- ★★★ **`dFrag` REJECTS A `call`.**  Combined with `HoareDensity.call_has_no_triple`, an
    unexpanded gadget can enter neither the master rule nor a `htriple_seq` chain. -/
theorem dFrag_rejects_call (n : String) (args : List GExpr) :
    dFrag (Circ.call n args MapExpr.idM) = false := rfl

/-! ⚠⚠★★★★★★ **`dFrag_accepts_the_shipped_body` IS DELETED — IT SAID `dFrag (gOnePrimeOn iE) = true`.**  `gOnePrimeOn_dFrag` was
    retracted in `DensityParametric` §21, so the anti-vacuity anchor this file used to lean on is
    gone: the shipped per-prime body is NO LONGER in the fragment.

    ⚠ It is not replaced by `= false` here, because at a SYMBOLIC `iE` the `GExpr.idx "Pmod" iE`
    inside a loop bound leaves kernel reduction stuck (the repo's recorded `#eval`-succeeds /
    `rfl`-times-out boundary); `Descent.MeasuredPPMGap` §1 pins the refutation by `#guard` at
    `iE := lit 0` instead.  What §1's rule still applies to non-vacuously are the FOUR surviving
    loops and the leaf gadgets of §2. -/

/-! ## §5. ⚠ WHERE THIS LEAVES (a) AND (b)

⚠⚠ **(a) IS NO LONGER CLOSED — RETRACTED 2026-08-13.**  It used to read "every `dFrag` gadget —
including all six shipped loops and the whole per-prime body — has a Hoare triple".  Since the
`gidneyModAddBackRec` retraction that is FALSE for `gLoop3`, `gUnloop3` and `gOnePrime`.  What holds
is: every gadget whose `…_dFrag` theorem SURVIVES has a triple from one theorem — that is `gLoop1`,
`gLoop2`, `gUnloop2`, `gLoop4` and §2's leaves.  The rules still compose on them (§3), and the
judgement still refuses unexpanded calls (§4).

**(b) is what remains**, and §4's `dFrag_rejects_H` says precisely why: the rail is closed under
everything the per-prime body does and closed OUT of the Hadamard band that creates the algorithm's
superposition.  Lifting it means re-proving `CircMzFragment.dFrag_channel_dSem` on the outer product
`f_to_vec dim f * (f_to_vec dim g)ᴴ` rather than on `pureOf dim f`; the diagonal is the `f = g`
slice of that statement. -/

/-! ## §6. Verifier gate -/

#verify_clean htriple_of_dFrag
#verify_clean htriple_of_dFrag_pointwise
#verify_clean gLoop1On_triple
#verify_clean gLoop2On_triple
#verify_clean gUnloop2On_triple
#verify_clean gLoop4On_triple
#verify_clean cxCascadeOn_triple
#verify_clean lookupOn_triple
#verify_clean mxSweepOn_triple
#verify_clean ventOn_triple
#verify_clean gidneyCompareOn_triple
#verify_clean modAddBackOn_triple
#verify_clean addConstMeasuredOn_triple
#verify_clean cascade_then_lookup_triple
#verify_clean dFrag_rejects_H
#verify_clean dFrag_rejects_call

end FormalRV.Shor.ProgramAdapters.Gidney2025.GadgetTriples
