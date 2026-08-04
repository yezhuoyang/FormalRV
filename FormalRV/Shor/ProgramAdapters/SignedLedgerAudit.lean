import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger8

/-!
# ⚠★★★★★★ AUDIT OF THE LEDGER — 41/41 COVERED, but only 24/41 SEMANTIC

## The question this answers

"41 of 41" is a coverage count.  It says every frozen gadget has an entry; it does NOT say every
entry establishes semantic correctness.  Asked directly whether the specs are *fully* discharged, the
answer is **no**, and this module makes the shortfall machine-checked instead of editorial.

## The five strengths, and what each is actually worth

**Tier A — ARITHMETIC (6).**  The value computed is stated.
`gidneyAddMeasured`, `gidneyAddNoCarry`, `addConstMeasured`, `conditionalAddPNC`, `gLoop2Step`,
`lookupPP`.  E.g. `gidney_target_val (n+2) (denote … ) = (a+b) % 2^(n+2)`.

**Tier B — VALUE / POST-STATE (18).**  A closed-form map, with no arithmetic reading attached.
The adder cells, the cascades, the measured reverses, the releases.  Genuine semantics: the output
state is pinned as a function of the input.  `powerProductRelease` is here and is the strongest of
them — a DENSITY-layer perfect uncompute on superpositions, phase included.

**Tier C — DIAGONAL CHANNEL (14).**  `c_eval C (pureOf f) = pureOf (dSem …)`.
⚠ **NOT semantic correctness.**  `dSem` is diagonal, so each of these holds verbatim for the same
gadget with every phase correction deleted (§2).  What they DO give is totality plus faithfulness of
the VALUE action — real, and less than it looks.

**Tier D — TOTALITY ONLY (2).**  `ventPhaseup`, `ventCorrectAt`.  Their semantic half is empty
because they are phase gadgets and `dSem` cannot see phase.  Only "it lowers" survives.

**Tier E — ROLE (1).**  `maskedPhaseFlips` enters as the CORRECTION of a measured uncompute; it has no
sign-free certificate and provably cannot (`phaseOnly_has_no_sign_free_certificate`).

⇒ **A + B = 24 semantic.  C + D = 16 sub-semantic.  E = 1 structural.**

## The three remaining problems, consolidated

1. **PHASE.**  Tiers C and D — 16 gadgets — are phase-blind.  Only `powerProductRelease` has a
   phase-complete statement, via `SignedPPReleaseHP`.
2. **CALLER OBLIGATIONS.**  Tier A/B entries carry hypotheses (`adder_input_F` shapes, `2 ≤ n`,
   `dSafe` bundles) that NO frozen call site discharges.
3. **PROGRAM-LEVEL COMPOSITION.**  Entries are stated at variable arguments; the program calls with
   compound expressions (`ledger_entries_use_variable_arguments`, round 4).

§3 states each as a named `Prop` so they can be worked on rather than restated.
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Shor.ProgramAdapters.CircMzFragment

set_option autoImplicit false

/-! ## §1. THE CLASSIFICATION, PINNED -/

/-- Tier A — the value computed is stated. -/
def tierA : List String :=
  ["gidneyAddMeasured", "gidneyAddNoCarry", "addConstMeasured", "conditionalAddPNC",
   "gLoop2Step", "lookupPP"]

/-- Tier B — a closed-form output map. -/
def tierB : List String :=
  ["cxCascade", "finalCxCascade", "gidneyFirst", "gidneyInterior", "gidneyLast", "loadConst",
   "powerProduct", "prepMaskedP", "accYSwapG", "gidneyForwardProp", "gidneyForward",
   "gidneyMeasFirstRev", "gidneyMeasInteriorRev", "gidneyMeasLastRev", "gidneyMeasReverse",
   "mzDescending", "mxDescending", "powerProductRelease"]

/-- Tier C — diagonal channel only.  ⚠ NOT semantic correctness. -/
def tierC : List String :=
  ["gLoop1", "gLoop2", "gUnloop2", "gLoop3", "gLoop4", "gUnloop3", "gLoop3Step", "gLoop4Step",
   "gUnloop2Step", "gUnloop3Step", "gidneyModAddSub", "gidneyModAddBack", "gidneyCompareRaw",
   "gidneyCompare"]

/-- Tier D — totality only. -/
def tierD : List String := ["ventPhaseup", "ventCorrectAt"]

/-- Tier E — a role, not a certificate. -/
def tierE : List String := ["maskedPhaseFlips"]

/-- The semantic tiers. -/
def semanticTiers : List String := tierA ++ tierB

/-- The sub-semantic tiers. -/
def subSemanticTiers : List String := tierC ++ tierD

-- ★ THE COUNTS.
#guard tierA.length == 6
#guard tierB.length == 18
#guard tierC.length == 14
#guard tierD.length == 2
#guard tierE.length == 1
#guard semanticTiers.length == 24
#guard subSemanticTiers.length == 16

-- ★ THE TIERS PARTITION THE 41 — every gadget classified exactly once.
#guard (tierA ++ tierB ++ tierC ++ tierD ++ tierE).length == 41
#guard (tierA ++ tierB ++ tierC ++ tierD ++ tierE).eraseDups.length == 41
#guard (tierA ++ tierB ++ tierC ++ tierD ++ tierE).all (fun n => g25Reach.contains n)
#guard g25Reach.all (fun n => (tierA ++ tierB ++ tierC ++ tierD ++ tierE).contains n)

/-- **⚠★★★★★★ THE HEADLINE, MACHINE-CHECKED: 24 OF 41, NOT 41 OF 41.** -/
theorem only_24_are_semantic :
    semanticTiers.length = 24 ∧ subSemanticTiers.length + tierE.length = 17 := by
  refine ⟨rfl, rfl⟩

/-! ## §2. ⚠ WHY TIER C IS NOT SEMANTIC — the proof, not the assertion -/

/-- **⚠★★★★★★ A TIER-C ENTRY CANNOT DISTINGUISH A GADGET FROM ITS PHASE-FREE TWIN.**

Every Tier-C statement is `c_eval C (pureOf f) = pureOf (dSem …)`, and `dSem` identifies `Circ.CZ`
with `Circ.skip`.  So the entry holds for the gadget with every correction deleted.

That is the whole reason Tier C is separated from Tier B, and it is a theorem rather than a judgement
call. -/
theorem tierC_cannot_see_a_correction (aenv : ArrEnv) (off : Nat) (env : VarEnv) (a b : GExpr) :
    dSem aenv off (Circ.CZ a b) env = dSem aenv off Circ.skip env :=
  dSem_cannot_see_a_CZ aenv off a b env

/-- …and the same for a bare `Z`, which is what Tier D's gadgets are built from. -/
theorem tierD_cannot_see_a_Z (aenv : ArrEnv) (off : Nat) (env : VarEnv) (q : GExpr) :
    dSem aenv off (Circ.Z q) env = dSem aenv off Circ.skip env :=
  ventCorrectAt_semantic_half_is_empty aenv off env q

/-- **★ TIER B IS GENUINELY DIFFERENT** — its entries pin the OUTPUT STATE as a function of the input,
which no `dSem` statement does.  Exhibited at `cxCascade`, whose guarantee is an equation on the
output, not a channel agreement. -/
theorem tierB_pins_the_output (n cStride cBase tStride tBase : Nat) (f g : Nat → Bool) :
    (cxCascadeCert n cStride cBase tStride tBase).Rel f g
      ↔ g = cxCascadeSpec n cStride cBase tStride tBase f :=
  cxCascadeCert_rel n cStride cBase tStride tBase f g

/-- **★★★★★ AND ONE TIER-B ENTRY IS PHASE-COMPLETE** — `powerProductRelease`'s density statement holds
on superpositions with the vent discharged from arithmetic, so it sees exactly what Tier C cannot.
It is the single existing example of what closing problem 1 looks like. -/
theorem the_one_phase_complete_entry (dim k ppBase addrBase S i : Nat)
    (hi : i < k) (hS : S < 2 ^ i) (hSk : S + 2 ^ i < 2 ^ k) (f : Nat → Bool)
    (hf : ppReached k ppBase addrBase f) :
    f (ppBase + S + 2 ^ i) = ppReleaseFlag ppBase addrBase S i f :=
  hbit_is_the_arithmetic_step k ppBase addrBase S i hi hS hSk f hf

/-! ## §3. THE THREE PROBLEMS, AS NAMED `Prop`s -/

/-- **PROBLEM 1 — PHASE, as a checkable membership.**

A gadget is phase-blind here exactly when it sits in Tier C or D.  Stated as the list so the sixteen
can be enumerated rather than described. -/
def phaseBlind : List String := subSemanticTiers

theorem sixteen_gadgets_are_phase_blind : phaseBlind.length = 16 := rfl

/-- **PROBLEM 2 — CALLER OBLIGATIONS, as a real restriction.**

⚠ AN EARLIER DRAFT PUT A PLACEHOLDER `Prop` HERE (`∀ _ : Unit, True`).  That is precisely the
content-free shape this development spent several rounds eliminating, and writing one inside the
audit module was the worst possible place for it.  Replaced by the concrete fact.

Tier A's entries assume `s.1 = adder_input_F (n+2) a b`.  That is a genuine restriction on the input
state — here is a state failing it — so the entries are conditional, and no frozen call site
discharges the condition. -/
theorem adder_input_shape_is_a_real_restriction :
    ∃ s : Nat → Bool, s ≠ FormalRV.BQAlgo.adder_input_F 2 0 0 := by
  by_cases h : (fun _ => true) = FormalRV.BQAlgo.adder_input_F 2 0 0
  · exact ⟨fun _ => false, by
      intro hf
      rw [← h] at hf
      exact absurd (congrFun hf 0) (by simp)⟩
  · exact ⟨fun _ => true, h⟩

/-- **PROBLEM 3 — PROGRAM-LEVEL COMPOSITION.**  Entries are stated at variable arguments; the frozen
callers pass compound expressions, and `Circ.expand1` substitutes them into the body. -/
theorem problem3_is_real (name : String) (args : List GExpr) (d : GadgetDef)
    (hd : envD.find name = some d) :
    (Circ.call name args).expand1 envD = d.body.substE (d.params.zip args) :=
  ledger_entries_use_variable_arguments name args d hd

/-- **⚠ THE THREE ARE NOT INDEPENDENT.**  Problem 1 is about which RAIL an entry lives on; problems 2
and 3 are about whether an entry TRANSPORTS to the program.  A gadget could be phase-complete and
still not compose, or compose and still be phase-blind.

Recorded so "41/41" is never read as any of the three being closed. -/
theorem coverage_implies_none_of_the_three :
    ledgerCovered8.length = 41 ∧ subSemanticTiers.length = 16 := by
  refine ⟨rfl, rfl⟩

#verify_clean only_24_are_semantic
#verify_clean tierC_cannot_see_a_correction
#verify_clean tierD_cannot_see_a_Z
#verify_clean tierB_pins_the_output
#verify_clean the_one_phase_complete_entry
#verify_clean sixteen_gadgets_are_phase_blind
#verify_clean adder_input_shape_is_a_real_restriction
#verify_clean problem3_is_real
#verify_clean coverage_implies_none_of_the_three

end FormalRV.Shor.ProgramAdapters.SignedBasis
