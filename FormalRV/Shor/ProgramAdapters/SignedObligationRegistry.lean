import FormalRV.Shor.ProgramAdapters.SignedVentClosure

/-!
# ★★★★★★ THE OBLIGATION REGISTRY — all 42 gadgets, their class, their spec, their status

## Why a registry, and why machine-checked

Scattered across this development are three entry points (`ofSignFree`, `releaseVentCert_of_flag`,
and the phase-only case), a classification measured over `envD`, and five closed gadgets.  Nothing
tied them together, so "which gadgets are done, and what exactly does each of the rest owe?" was
answerable only by reading twenty-five modules.

This module answers it in one place, and the classification is COMPUTED from the frozen environment
and pinned by `#guard`, not written down.  If a gadget body changes, the build breaks rather than the
registry going stale.

⚠★★★★★★ CORRECTION (2026-08-02).  This header used to continue: "because `ClosedGadget` (§3) carries
the actual `GadgetCert`, a gadget cannot be listed as closed without exhibiting one: the registry
cannot be cheated by editing a list."  **THE SECOND HALF WAS FALSE.**  `ClosedGadget`'s only
cross-field invariant is `classOk`, which constrains the CLASS LABEL; the `cert` field is
unconstrained by `name`, so the identity certificate can be registered under any name.  The
counterexample is compiled, as a term, in `SignedRegistryLink.theRegistryCheat`.

What `ClosedGadget` actually guarantees is exactly two things: that SOME certificate was exhibited,
and that the recorded class matches the computed one.  Both are real; neither is "uncheatable".

⇒ USE `SignedRegistryLink.RealizedGadget` INSTEAD.  It adds the missing field —
`realizes : SignedGadget dim [] env 0 body cert.map` — which ties the certificate's map to the frozen
body itself, and re-registers all five sign-free gadgets through it.  `ClosedGadget` is kept only
because the correction above needs something to exhibit the defect against.

## The classification, and what each class OWES

    class      | count | entry point                | remaining obligation
    -----------|-------|----------------------------|----------------------------------------
    signFree   |  11   | `GadgetCert.ofSignFree`    | identify π; `LowersToUnitary` + `WellTyped`
    phaseOnly  |   1   | (none yet)                 | sign accounting for `Rz`/`CZ`
    measured   |  29   | `releaseVentCert_of_flag`  | flag-recoverability per release site

`signFree` needs no vent: `X`/`CX`/`CCX` all carry `σ = fun _ => false`.
`measured` needs exactly ONE thing, by `SignedVentClosure`: that the released wire is a function of
the rest.  The vent correction is then constructed, not assumed.
`phaseOnly` is the single gadget (`maskedPhaseFlips`) whose sign is real but which contains no
measurement — it is the one class with no entry point yet, and the registry says so.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

set_option autoImplicit false

/-! ## §1. THE CLASSIFICATION — computed from `envD`, not written down -/

/-- Which specification a gadget must satisfy.  Determined by its INLINED body, because `call` is
what puts most gadgets outside the straight-line fragment before inlining. -/
inductive GadgetClass where
  /-- Straight-line after inlining: no sign, no measurement. -/
  | signFree
  /-- Diagonal phase but no measurement — a real sign, no release. -/
  | phaseOnly
  /-- Contains an X-basis release: needs a vent. -/
  | measured
  deriving DecidableEq, Repr

/-- The classifier, applied to an inlined body. -/
def classifyBody (c : Circ) : GadgetClass :=
  if straightLine c then GadgetClass.signFree
  else if c.classicalFree then GadgetClass.phaseOnly
  else GadgetClass.measured

/-- The class of a named frozen gadget. -/
def classifyName (n : String) : GadgetClass :=
  match envD.find n with
  | some d => classifyBody (Circ.expand envD 7 d.body)
  | none => GadgetClass.measured

-- ★ THE PARTITION, PINNED.  42 = 11 + 1 + 30.
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.signFree)).length == 11
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.phaseOnly)).length == 1
-- ⚠ 29 → 30 and 41 → 42 WHEN `gidneyModAddBackRec` ENTERED THE REACHABLE SET.  MEASURED: the
--   `signFree == 11` and `phaseOnly == 1` guards above still hold unchanged, so the new gadget
--   classifies as `measured`, and 11 + 1 + 30 = 42 still partitions the set.
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.measured)).length == 30
#guard g25Reach.length == 42

-- ★ THE NAMES, PINNED — so a reader need not recompute them.
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.signFree))
        == ["cxCascade", "finalCxCascade", "gidneyFirst", "gidneyInterior", "gidneyLast",
            "loadConst", "powerProduct", "prepMaskedP", "accYSwapG", "gidneyForwardProp",
            "gidneyForward"]
#guard (g25Reach.filter (fun n => classifyName n == GadgetClass.phaseOnly))
        == ["maskedPhaseFlips"]

-- ★ NEGATIVE CONTROL — the classifier is not constant.  A cascade is sign-free, the release loop
-- is measured, and the vent's table is phase-only: three different answers on three real gadgets.
#guard classifyName "cxCascade" == GadgetClass.signFree
#guard classifyName "mxDescending" == GadgetClass.measured
#guard classifyName "maskedPhaseFlips" == GadgetClass.phaseOnly

/-! ## §2. WHAT EACH CLASS OWES, AS A `Prop` -/

/-- **The obligation for a sign-free gadget**: exhibit its value map.  The certificate then follows
with no further hypothesis, because `X`/`CX`/`CCX` carry no sign. -/
def SignFreeObligation (π : (Nat → Bool) → (Nat → Bool)) (spec : (Nat → Bool) → (Nat → Bool)) : Prop :=
  ∀ f, π f = spec f

/-- **The obligation for a measured gadget**: ON THE REACHED STATES `P`, the released wire is a
function of the rest.

By `SignedVentClosure` this is not merely sufficient but NECESSARY, and given it the vent correction
is constructed.  So this single `Prop` is the whole remaining content of the measured class.

⚠ `P` is STRUCTURAL.  This obligation was first written without it, and
`flagRecoverable_unconditional_is_contradictory` proves that form is unsatisfiable at every `j` and
`φ` — `φ` cannot ignore wire `j` and equal it.  The third conjunct forbids the other degeneracy:
`P` must accept a state whose released wire is SET, or the certificate covers only the states the
release is not for (`release_alone_forces_degenerate_Pre`).

⇒ discharging this for a real release site means identifying the gadget's reachable set, not just
naming a `φ`. -/
def MeasuredObligation (P : (Nat → Bool) → Prop) (j : Nat) (φ : (Nat → Bool) → Bool) : Prop :=
  IgnoresWire φ j ∧ (∀ f, P f → f j = φ f) ∧ (∃ f, P f ∧ f j = true)

/-- Discharging `MeasuredObligation` produces the certificate — the class's entry point, with the
obligation as its only input. -/
def certOfMeasuredObligation (P : (Nat → Bool) → Prop) (j : Nat) (b : Bool)
    (φ : (Nat → Bool) → Bool) (h : MeasuredObligation P j φ) : GadgetCert :=
  releaseVentCert_of_flag j b P φ h.1 h.2.1

/-- **★ THE MEASURED OBLIGATION IS SATISFIABLE** — with the mirror witness, so the 29 gadgets are
routed through a hypothesis that can actually be met.  This check is the one the earlier version
lacked. -/
theorem measuredObligation_satisfiable :
    MeasuredObligation mirrorsWireZero 1 flagFromWireZero :=
  ventWitness_is_jointly_satisfiable

/-- **★ AND ITS `P` IS LOAD-BEARING** — the always-true precondition FAILS the obligation, because
its second conjunct is then the contradictory unconditional form. -/
theorem measuredObligation_rejects_trivial_P (j : Nat) (φ : (Nat → Bool) → Bool) :
    ¬ MeasuredObligation (fun _ => True) j φ := by
  rintro ⟨hig, hflag, -⟩
  exact flagRecoverable_unconditional_is_contradictory j φ hig (fun f => hflag f trivial)

/-! ## §3. THE REGISTRY ENTRY — a gadget cannot be listed closed without its certificate -/

/-- **⚠ A CLOSED GADGET — WEAKER THAN ITS ORIGINAL DOCSTRING CLAIMED.**

Carries the name, the class, and a certificate.  There is no field for "status", so a gadget is
listed closed exactly when this structure exists for it and a real `GadgetCert` was exhibited.

⚠ But NOTHING here relates `cert` to `name`.  The original docstring said "the registry therefore
cannot be cheated by editing a list"; that was false, and `SignedRegistryLink.theRegistryCheat`
compiles the counterexample.  For the linked version see `RealizedGadget`. -/
structure ClosedGadget where
  /-- The frozen gadget's name in `envD`. -/
  name : String
  /-- Its class, which must agree with the computed classification (`classOk`). -/
  cls : GadgetClass
  /-- The certificate.  ⚠ NOT constrained to be about `name` — see `RealizedGadget.realizes`. -/
  cert : GadgetCert
  /-- The class recorded matches the class COMPUTED from the frozen body. -/
  classOk : classifyName name = cls

/-- `cxCascade`, registered — the certificate is the one carrying `cxCascadeSpec`. -/
def cxCascadeClosed (n cStride cBase tStride tBase : Nat) : ClosedGadget where
  name := "cxCascade"
  cls := GadgetClass.signFree
  cert := cxCascadeCert n cStride cBase tStride tBase
  classOk := rfl

/-- `loadConst`, registered. -/
def loadConstClosed (W d : Nat) : ClosedGadget where
  name := "loadConst"
  cls := GadgetClass.signFree
  cert := loadConstCert W d
  classOk := rfl

/-- `prepMaskedP`, registered. -/
def prepMaskedPClosed (W pc flag : Nat) : ClosedGadget where
  name := "prepMaskedP"
  cls := GadgetClass.signFree
  cert := prepMaskedPCert W pc flag
  classOk := rfl

/-- Every registered gadget's certificate discharges the phase obligation — `hclean`, for free,
because the certificate carries it. -/
theorem closedGadget_phase (G : ClosedGadget) (f : Nat → Bool) (hf : G.cert.Pre f) :
    G.cert.map.sg f = false := G.cert.phase f hf

/-! ## §4. NON-VACUITY AND THE ATTRIBUTABLE NEGATIVE CONTROL -/

/-- NON-VACUITY: the registry is inhabited, and its `classOk` field really is checked against the
frozen environment — `rfl` above would fail if the recorded class were wrong. -/
theorem cxCascadeClosed_class (n cStride cBase tStride tBase : Nat) :
    (cxCascadeClosed n cStride cBase tStride tBase).cls = GadgetClass.signFree := rfl

/-- **★ THE `classOk` FIELD IS LOAD-BEARING** — registering `mxDescending` as sign-free is
impossible, because the computed class is `measured`.  The registry cannot be cheated by mislabelling
a gadget. -/
theorem mxDescending_is_measured : classifyName "mxDescending" = GadgetClass.measured := rfl

theorem cannot_register_measured_as_signFree :
    classifyName "mxDescending" ≠ GadgetClass.signFree := by
  -- ⚠ no `decide` in a real theorem (project rule): `rfl` on the computed class, then `cases`.
  rw [mxDescending_is_measured]
  intro h
  cases h

/-- **★ THE THREE CLASSES ARE GENUINELY DIFFERENT OBLIGATIONS** — a sign-free gadget needs no `φ`,
a measured one does, and `maskedPhaseFlips` is neither.  Recorded so the registry's partition is
seen to carry content rather than being a relabelling. -/
theorem classes_are_distinct :
    GadgetClass.signFree ≠ GadgetClass.measured
      ∧ GadgetClass.phaseOnly ≠ GadgetClass.measured
      ∧ GadgetClass.signFree ≠ GadgetClass.phaseOnly := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

#verify_clean measuredObligation_satisfiable
#verify_clean measuredObligation_rejects_trivial_P
#verify_clean closedGadget_phase
#verify_clean cxCascadeClosed_class
#verify_clean mxDescending_is_measured
#verify_clean cannot_register_measured_as_signFree
#verify_clean classes_are_distinct

end FormalRV.Shor.ProgramAdapters.SignedBasis
